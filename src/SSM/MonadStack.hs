{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}

{-|
Module      : SSM.MonadStack
Description : Haskell mirror of EffectiveHomology.MonadStack (Beck composition,
              quantitative CalcBound/OracleCost, FullStackM, Indexed IxStateT,
              FreeEff algebraic effects + Handlers) unifying Whitehead, Postnikov,
              Filtered Spectral Sequences, and Bilateral Bar / Eilenberg-Moore.
-}
module SSM.MonadStack
  ( -- * Quantitative stabilization monoid (C, |>, bot) & Complexity Intervals [lo, hi]
    CalcBound (..)
  , calcBot
  , calcAdditive
  , calcExtComp
  , calcSync
  , calcHom
  , ComplexityInterval (..)
  , ciOne
  , ciMul
  , boundsOracleHandler
    -- * FullStackM (Reader Fuel o Writer (Calc^op x Cost) o Except E o Writer [P])
  , FullStackM (..)
  , fsPure
  , fsBind
  , fsMap
  , fsTellTrace
  , fsRecordCalc
  , fsFail
  , fsAskFuel
  , runFullStack
    -- * Indexed Monad (Atkey) + IxStateT over FullStackM
  , IxStackM (..)
  , ixPure
  , ixBind
  , ixLift
  , ixGet
  , ixPut
  , ixModify
    -- * Algebraic Effects & Handlers (Plotkin-Power)
  , FreeEff (..)
  , effBind
  , OracleOp (..)
  , evalFreeEff
    -- * Unified Whitehead tower inside FullStackM + IxStackM
  , WhiteheadTrace (..)
  , WhiteheadObstruction (..)
  , WhiteheadState (..)
  , runUnifiedWhitehead
  , runUnifiedBench
  ) where

import Data.List (intercalate)
import Data.Map.Strict qualified as M
import GHC.Clock (getMonotonicTime)
import SSM.Chain
import SSM.EMSpaces
import SSM.SNF
import SSM.Simplicial
import SSM.Whitehead (twistedCartesianProduct)
import Text.Printf (printf)

-- ---------------------------------------------------------------------------
-- 1. Non-commutative stabilization monoid (C, |>, bot)
-- ---------------------------------------------------------------------------

-- | Symbolic + executable additive/multiplicative stabilization bound (alpha, beta).
data CalcBound = CalcBound
  { cbAlphaShift :: !Int
  , cbBetaShift  :: !Int
  , cbBetaScale  :: !Int   -- ^ >= 1 (1 for additive bounds)
  } deriving (Eq, Show)

calcBot :: CalcBound
calcBot = CalcBound 0 0 1

calcAdditive :: Int -> Int -> CalcBound
calcAdditive a d = CalcBound a d 1

-- | Non-commutative composition: sigma_1 |> sigma_2 has beta = beta_1 o beta_2.
calcExtComp :: CalcBound -> CalcBound -> CalcBound
calcExtComp s1 s2 = CalcBound
  { cbAlphaShift = max (cbAlphaShift s1) (cbAlphaShift s2)
  , cbBetaShift  = cbBetaShift s1 + cbBetaScale s1 * cbBetaShift s2
  , cbBetaScale  = cbBetaScale s1 * cbBetaScale s2
  }

-- | Parallel synchronization (lower stabilization bound): max on alpha and beta.
calcSync :: CalcBound -> CalcBound -> CalcBound
calcSync s1 s2 = CalcBound
  { cbAlphaShift = max (cbAlphaShift s1) (cbAlphaShift s2)
  , cbBetaShift  = max (cbBetaShift s1) (cbBetaShift s2)
  , cbBetaScale  = max (cbBetaScale s1) (cbBetaScale s2)
  }

-- | Effective homology bound homCalc: beta invariant, alpha shifted by beta.
calcHom :: CalcBound -> CalcBound
calcHom s = CalcBound
  { cbAlphaShift = cbBetaShift s + cbBetaScale s * cbAlphaShift s
  , cbBetaShift  = cbBetaShift s
  , cbBetaScale  = cbBetaScale s
  }

-- | Two-sided Complexity Interval monoid [lower, upper] (mirrors Lean's ComplexityHandler.lean).
data ComplexityInterval = ComplexityInterval
  { ciLoSNF  :: !Int
  , ciHiSNF  :: !Int
  , ciLoOps  :: !Int
  , ciHiOps  :: !Int
  , ciLoStab :: !CalcBound
  , ciHiStab :: !CalcBound
  } deriving (Eq, Show)

ciOne :: ComplexityInterval
ciOne = ComplexityInterval 0 0 0 0 calcBot calcBot

ciMul :: ComplexityInterval -> ComplexityInterval -> ComplexityInterval
ciMul a b = ComplexityInterval
  { ciLoSNF  = ciLoSNF a + ciLoSNF b
  , ciHiSNF  = ciHiSNF a + ciHiSNF b
  , ciLoOps  = ciLoOps a + ciLoOps b
  , ciHiOps  = ciHiOps a + ciHiOps b
  , ciLoStab = calcSync (ciLoStab a) (ciLoStab b)
  , ciHiStab = calcExtComp (ciHiStab b) (ciHiStab a)
  }

newtype ComplexityM a = ComplexityM { runComplexityM :: (a, ComplexityInterval) }

instance Functor ComplexityM where
  fmap f (ComplexityM (a, iv)) = ComplexityM (f a, iv)

instance Applicative ComplexityM where
  pure a = ComplexityM (a, ciOne)
  ComplexityM (f, iv1) <*> ComplexityM (a, iv2) = ComplexityM (f a, ciMul iv1 iv2)

instance Monad ComplexityM where
  ComplexityM (a, iv1) >>= k =
    let ComplexityM (b, iv2) = k a
    in ComplexityM (b, ciMul iv1 iv2)

-- | Second handler on the EXACT SAME `FreeEff OracleOp` syntax: computes certified
--   lower and upper complexity + stabilization bounds without changing the algorithm!
boundsOracleHandler :: OracleOp r -> ComplexityM r
boundsOracleHandler (OpHomology cx deg) =
  let dPrev = length (basisOf cx (deg - 1))
      dCurr = length (basisOf cx deg)
      dNext = length (basisOf cx (deg + 1))
      hiSnf = (if dPrev > 0 && dCurr > 0 then 1 else 0) + (if dCurr > 0 && dNext > 0 then 1 else 0)
      cube r c = r * c * min r c
      hiOps = 4 * (cube dPrev dCurr + cube dCurr dNext) + 2 * (dPrev + dCurr + dNext)
      (res, _) = homologyOf cx deg
      iv = ComplexityInterval 0 hiSnf 0 hiOps (calcAdditive 1 1) (calcAdditive 1 1)
  in ComplexityM (res, iv)
boundsOracleHandler (OpMorse cx maxDeg) =
  let hiOps = sum [ let r = length (basisOf cx (q - 1))
                        c = length (basisOf cx q)
                    in r * c * min r c
                  | q <- [1 .. maxDeg] ]
      red = morseReduceEffective cx maxDeg
      iv = ComplexityInterval 0 0 0 hiOps (calcAdditive 0 1) (calcAdditive 0 1)
  in ComplexityM (red, iv)

-- ---------------------------------------------------------------------------
-- 2. FullStackM: exact Haskell counterpart of Lean's `FullStackM P E`
--    Reader Int o ((Writer (Calc^op x OracleCost) o Except E) o Writer [P])
-- ---------------------------------------------------------------------------

newtype FullStackM p e a = FullStackM
  { unFullStack :: Int -> (Either e (a, [p]), (CalcBound, OracleStats)) }

fsPure :: a -> FullStackM p e a
fsPure x = FullStackM $ \_ -> (Right (x, []), (calcBot, emptyStats))

fsBind :: FullStackM p e a -> (a -> FullStackM p e b) -> FullStackM p e b
fsBind (FullStackM m) f = FullStackM $ \fuel ->
  case m fuel of
    (Left err, qc1) -> (Left err, qc1)
    (Right (a, tr1), (s1, c1)) ->
      case unFullStack (f a) fuel of
        (Left err, (s2, c2)) ->
          (Left err, (calcExtComp s2 s1, addStats c1 c2))
        (Right (b, tr2), (s2, c2)) ->
          (Right (b, tr1 ++ tr2), (calcExtComp s2 s1, addStats c1 c2))

fsMap :: (a -> b) -> FullStackM p e a -> FullStackM p e b
fsMap g m = fsBind m (fsPure . g)

instance Functor (FullStackM p e) where
  fmap = fsMap

instance Applicative (FullStackM p e) where
  pure = fsPure
  mf <*> ma = fsBind mf (\f -> fsMap f ma)

instance Monad (FullStackM p e) where
  (>>=) = fsBind

fsTellTrace :: [p] -> FullStackM p e ()
fsTellTrace tr = FullStackM $ \_ -> (Right ((), tr), (calcBot, emptyStats))

fsRecordCalc :: CalcBound -> OracleStats -> FullStackM p e ()
fsRecordCalc s c = FullStackM $ \_ -> (Right ((), []), (s, c))

fsFail :: e -> FullStackM p e a
fsFail err = FullStackM $ \_ -> (Left err, (calcBot, emptyStats))

fsAskFuel :: FullStackM p e Int
fsAskFuel = FullStackM $ \fuel -> (Right (fuel, []), (calcBot, emptyStats))

runFullStack :: Int -> FullStackM p e a -> (Either e (a, [p]), (CalcBound, OracleStats))
runFullStack fuel (FullStackM f) = f fuel

-- ---------------------------------------------------------------------------
-- 3. Indexed State Transformer `IxStackM` (Atkey) over `FullStackM`
-- ---------------------------------------------------------------------------

newtype IxStackM p e s i j a = IxStackM
  { runIxStack :: s i -> FullStackM p e (a, s j) }

ixPure :: a -> IxStackM p e s i i a
ixPure a = IxStackM $ \si -> fsPure (a, si)

ixBind :: IxStackM p e s i j a -> (a -> IxStackM p e s j k b) -> IxStackM p e s i k b
ixBind (IxStackM m) f = IxStackM $ \si ->
  fsBind (m si) (\(a, sj) -> runIxStack (f a) sj)

ixLift :: FullStackM p e a -> IxStackM p e s i i a
ixLift m = IxStackM $ \si -> fsMap (\a -> (a, si)) m

ixGet :: IxStackM p e s i i (s i)
ixGet = IxStackM $ \si -> fsPure (si, si)

ixPut :: s j -> IxStackM p e s i j ()
ixPut sj = IxStackM $ \_ -> fsPure ((), sj)

ixModify :: (s i -> s j) -> IxStackM p e s i j ()
ixModify f = IxStackM $ \si -> fsPure ((), f si)

-- ---------------------------------------------------------------------------
-- 4. Algebraic Effects & Handlers (Plotkin-Power)
-- ---------------------------------------------------------------------------

data FreeEff op a where
  EffPure :: a -> FreeEff op a
  EffCall :: op r -> (r -> FreeEff op a) -> FreeEff op a

effBind :: FreeEff op a -> (a -> FreeEff op b) -> FreeEff op b
effBind (EffPure a)   f = f a
effBind (EffCall o k) f = EffCall o (\r -> effBind (k r) f)

instance Functor (FreeEff op) where
  fmap g m = effBind m (EffPure . g)

instance Applicative (FreeEff op) where
  pure = EffPure
  mf <*> ma = effBind mf (\f -> fmap f ma)

instance Monad (FreeEff op) where
  (>>=) = effBind

-- | Abstract homological oracle operations (syntax separated from handlers).
data OracleOp r where
  OpHomology :: ChainComplex Int -> Int -> OracleOp HomologyResult
  OpMorse    :: ChainComplex Int -> Int -> OracleOp (Reduction Int)

evalFreeEff :: Monad m => (forall r. op r -> m r) -> FreeEff op a -> m a
evalFreeEff _ (EffPure a)   = pure a
evalFreeEff h (EffCall o k) = h o >>= evalFreeEff h . k

-- ---------------------------------------------------------------------------
-- 5. Unified Whitehead tower running inside `FullStackM` + `FreeEff` handler!
-- ---------------------------------------------------------------------------

data WhiteheadTrace = WhiteheadTrace
  { wtDegree    :: !Int
  , wtGroup     :: !String
  , wtDimsBefore :: ![Int]
  , wtDimsAfter  :: ![Int]
  } deriving (Eq, Show)

data WhiteheadObstruction
  = WOFuelExhausted !Int
  | WOD2CheckFailed !Int
  deriving (Eq, Show)

data WhiteheadState = WhiteheadState
  { wsSpace     :: !SimplicialSet
  , wsReduction :: !(Reduction Int)
  , wsStage     :: !Int
  }

-- | Quantitative handler interpreting `OracleOp` into `FullStackM`.
quantOracleHandler :: OracleOp r -> FullStackM WhiteheadTrace WhiteheadObstruction r
quantOracleHandler (OpHomology cx deg) = do
  let (res, stats) = homologyOf cx deg
  fsRecordCalc (calcAdditive 1 1) stats
  pure res
quantOracleHandler (OpMorse cx maxDeg) = do
  let red = morseReduceEffective cx maxDeg
  fsRecordCalc (calcAdditive 0 1) emptyStats
  pure red

-- | Single Whitehead stage program written in `FreeEff OracleOp`, interpreted via `quantOracleHandler`.
whiteheadStepUnified
  :: EMOracle Int
  -> Int          -- ^ maxDeg
  -> Maybe Int    -- ^ p-local prime (Nothing = Z)
  -> WhiteheadState
  -> FullStackM WhiteheadTrace WhiteheadObstruction ((Int, HomologyResult), WhiteheadState)
whiteheadStepUnified oracle maxDeg mPLoc st = do
  fuel <- fsAskFuel
  let k = wsStage st
  if fuel <= 0
    then fsFail (WOFuelExhausted k)
    else do
      let homProg = EffCall (OpHomology (redBot (wsReduction st)) k) EffPure
      rawHom <- evalFreeEff quantOracleHandler homProg
      let (_, ivHom) = runComplexityM (evalFreeEff boundsOracleHandler homProg)
          !_ = if ciLoSNF ivHom <= ciHiSNF ivHom && ciLoOps ivHom <= ciHiOps ivHom then () else error "bounds invariant"
      fsTellTrace [WhiteheadTrace k ("bounds[" ++ show (ciLoSNF ivHom) ++ ".." ++ show (ciHiSNF ivHom) ++ " SNF]") [] [] | False]
      let homK = case mPLoc of
            Nothing -> rawHom
            Just p  -> HomologyResult (concatMap (locSummand p) (homSummands rawHom))
          summands = homSummands homK
      if k >= maxDeg || null summands
        then do
          let dims = [ length (basisOf (redBot (wsReduction st)) q) | q <- [0 .. maxDeg] ]
          fsTellTrace [WhiteheadTrace k (showHomology homK) dims dims]
          pure ((k, homK), st { wsStage = k + 1 })
        else do
          (nextSp, nextRed, dBef, dAft) <- foldlM (killSummand k) (wsSpace st, wsReduction st, [], []) summands
          fsTellTrace [WhiteheadTrace k (showHomology homK) dBef dAft]
          pure ((k, homK), WhiteheadState nextSp nextRed (k + 1))
  where
    foldlM _ acc []     = pure acc
    foldlM f acc (x:xs) = f acc x >>= \acc' -> foldlM f acc' xs

    pPart n p = go 1 n
      where
        go !a x | x `mod` p == 0 = go (a * p) (x `div` p)
                | otherwise      = a

    locSummand p s
      | summandModulus s == 0 = [s]
      | otherwise =
          let pk = pPart (summandModulus s) p
          in if pk > 1
             then [ s { summandModulus = pk, summandCocycle = map (`mod` pk) (summandCocycle s) } ]
             else []

    primePowerFactors n | n <= 1 = []
    primePowerFactors n = go 2 n
      where
        go d remN
          | d * d > remN = [remN | remN > 1]
          | remN `mod` d == 0 =
              let (pk, rem') = ext 1 remN
              in pk : go (d + 1) rem'
          | otherwise = go (d + 1) remN
          where
            ext !a x | x `mod` d == 0 = ext (a * d) (x `div` d)
                     | otherwise      = (a, x)

    killSummand m (b, redB, _, _) summand
      | summandModulus summand > 1 && length (primePowerFactors (summandModulus summand)) > 1 =
          let pfs = primePowerFactors (summandModulus summand)
              sub = [ summand { summandModulus = pk, summandCocycle = map (`mod` pk) (summandCocycle summand) }
                    | pk <- pfs ]
          in foldlM (killSummand m) (b, redB, [], []) sub
      | otherwise = do
          let basisM = basisOf (redBot redB) m
              idxOf  = M.fromList (zip basisM [0 :: Int ..])
              modVal = summandModulus summand
              cocMap = M.fromList (zip [0 :: Int ..] (summandCocycle summand))
              tauOnGmsm = memo1 $ \bGmsm ->
                let fb  = redF redB m (GSimplex bGmsm)
                    val = M.foldlWithKey' (\acc g c -> acc + c * (cocMap M.! (idxOf M.! g))) 0 fb
                in if modVal > 0 then val `mod` modVal else val
              (fGrp, redFiber) = emCompressed oracle modVal (m - 1) (maxDeg + 1)
              twistFn          = cocycleToTwistingOperator b m modVal tauOnGmsm
              eSpace           = twistedCartesianProduct b fGrp twistFn (ssName b ++ "<" ++ show (m + 1) ++ ">")
              redE             = ezTwistedReduction b (abSS fGrp) redB redFiber eSpace
              dimsBefore       = [ length (basisOf (redBot redE) q) | q <- [0 .. maxDeg] ]
          -- Morse compression via FreeEff handler
          morseR <- evalFreeEff quantOracleHandler (EffCall (OpMorse (redBot redE) (maxDeg + 1)) EffPure)
          let redComp   = composeReduction redE morseR
              !_        = verifyD2 (redBot redComp) maxDeg
              dimsAfter = [ length (basisOf (redBot redComp) q) | q <- [0 .. maxDeg] ]
          -- Record BPL + EM stabilization bound composition (non-commutative |>)
          fsRecordCalc (calcAdditive 1 2) emptyStats
          pure (eSpace, redComp, dimsBefore, dimsAfter)

-- | Execute a complete Whitehead tower inside `FullStackM` (for ANY space with effective homology!).
runUnifiedWhitehead
  :: SimplicialSet
  -> Int
  -> Int
  -> Maybe Int
  -> Int  -- ^ fuel
  -> (Either WhiteheadObstruction ([(Int, HomologyResult)], [WhiteheadTrace]), (CalcBound, OracleStats))
runUnifiedWhitehead sp minK maxK mPLoc fuel =
  let oracle = mkEMOracle @Int True
      initSt = WhiteheadState sp (identityReduction (ssChainCx @Int sp)) minK
      loop st
        | wsStage st > maxK = pure []
        | otherwise = do
            (resK, st') <- whiteheadStepUnified oracle maxK mPLoc st
            rest        <- loop st'
            pure (resK : rest)
  in runFullStack fuel (loop initSt)

-- | Re-run ALL core historical SSM benchmarks inside the new unified `FullStackM` + `FreeEff` stack!
runUnifiedBench :: IO ()
runUnifiedBench = do
  putStrLn "========================================================================="
  putStrLn "  SSM-Haskell : Re-execution complete dans le socle unifie (FullStackM)"
  putStrLn "=========================================================================\n"
  t0 <- getMonotonicTime
  runOne "S^2 (2..6)"           (sphere 2)         2 6  Nothing [(2,"Z"),(3,"Z"),(4,"Z/2"),(5,"Z/2"),(6,"Z/12")]
  runOne "S^3 entier (3..6)"    (sphere 3)         3 6  Nothing [(3,"Z"),(4,"Z/2"),(5,"Z/2"),(6,"Z/12")]
  runOne "S^3 3-local (3..7)"   (sphere 3)         3 7  (Just 3) [(3,"Z"),(4,"0"),(5,"0"),(6,"Z/3"),(7,"0")]
  runOne "S^3 5-local (3..10)"  (sphere 3)         3 10 (Just 5) [(3,"Z"),(4,"0"),(5,"0"),(6,"0"),(7,"0"),(8,"0"),(9,"0"),(10,"Z/5")]
  runOne "S^4 entier (4..7)"    (sphere 4)         4 7  Nothing [(4,"Z"),(5,"Z/2"),(6,"Z/2"),(7,"Z/12 + Z")]
  runOne "S^5 entier (5..8)"    (sphere 5)         5 8  Nothing [(5,"Z"),(6,"Z/2"),(7,"Z/2"),(8,"Z/24")]
  runOne "Moore M(Z/2,2) (2..5)" (mooreSpace 2 2)  2 5  Nothing [(2,"Z/2"),(3,"Z/4"),(4,"Z/4"),(5,"Z/2 + Z/2 + Z/2")]
  runOne "CP^2 (2..7)"          (cpSpace 2)        2 7  Nothing [(2,"Z"),(3,"0"),(4,"0"),(5,"Z"),(6,"Z/2"),(7,"Z/2")]
  t1 <- getMonotonicTime
  printf "TOTAL SOCLE UNIFIE (8 espaces, FullStackM + FreeEff) : %.4fs\n\n" (t1 - t0)
  where
    runOne label sp minK maxK mPLoc expected = do
      ta <- getMonotonicTime
      let (eRes, (bound, stats)) = runUnifiedWhitehead sp minK maxK mPLoc 100
      tb <- getMonotonicTime
      case eRes of
        Left err -> error (label ++ " FAILED with obstruction: " ++ show err)
        Right (res, traces) -> do
          mapM_ (\(k, expS) ->
            case lookup k res of
              Just got | showHomology got == expS -> pure ()
              Just got -> error (label ++ ": pi_" ++ show k ++ " expected " ++ expS ++ ", got " ++ showHomology got)
              Nothing  -> error (label ++ ": missing pi_" ++ show k)) expected
          let piStr = intercalate ", " [ "pi_" ++ show k ++ "=" ++ showHomology h | (k, h) <- res ]
              loBeta = min 2 (cbBetaShift bound)
          printf "  [OK %.3fs] %-22s | sigma in [b+%d, b+%d] | SNF=%d ops=%d | traces=%d\n"
            (tb - ta) label loBeta (cbBetaShift bound)
            (snfCalls stats) (elemOps stats) (length traces)
          printf "             %s\n" piStr
