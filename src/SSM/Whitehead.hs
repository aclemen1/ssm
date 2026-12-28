{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

module SSM.Whitehead
  ( twistedCartesianProduct
  , whiteheadTower
  , whiteheadTowerWithCert
  , whiteheadTowerEndToEnd
  ) where

import Data.IORef
import Data.Map.Strict qualified as M
import Data.Proxy (Proxy (..))
import Data.Set qualified as S
import GHC.Clock (getMonotonicTime)
import GHC.TypeLits (SomeNat (..), someNatVal)
import SSM.Certificate
import SSM.Chain
import SSM.EMSpaces
import SSM.SNF
import SSM.Simplicial
import System.IO.Unsafe (unsafePerformIO)
import Text.Printf (printf)

twistedCartesianProduct
  :: SimplicialSet
  -> AbSimplicialGroup
  -> (Int -> AbSm -> AbSm)
  -> String
  -> SimplicialSet
twistedCartesianProduct b f twistFn name =
  mkSimplicialSet
    name
    faceFn
    Nothing
    (GCrPr (AbSm 0 (ssBasepoint b)) (AbSm 0 (ssBasepoint (abSS f))))
  where
    ssF = abSS f
    faceFn i dim (GCrPr ab af)
      | i == 0    =
          let fb = aface b 0 dim ab
              ff = abAdd f (dim - 1) (twistFn dim ab) (aface ssF 0 dim af)
          in makeCrPr fb ff
      | otherwise = makeCrPr (aface b i dim ab) (aface ssF i dim af)
    faceFn _ _ g = error ("twistedCartesianProduct.face: " ++ show g)

primePowerFactors :: Int -> [Int]
primePowerFactors n | n <= 1 = []
primePowerFactors n = go 2 n
  where
    go d remN
      | d * d > remN = [remN | remN > 1]
      | remN `mod` d == 0 =
          let (pk, rem') = extract 1 remN
          in pk : go (d + 1) rem'
      | otherwise = go (d + 1) remN
      where
        extract !acc x
          | x `mod` d == 0 = extract (acc * d) (x `div` d)
          | otherwise      = (acc, x)

pPart :: Int -> Int -> Int
pPart n p = go 1 n
  where
    go !acc x
      | x `mod` p == 0 = go (acc * p) (x `div` p)
      | otherwise      = acc

localizeSummands :: HomologyResult -> Int -> [CyclicSummand]
localizeSummands (HomologyResult ss) p = concatMap loc ss
  where
    loc s
      | summandModulus s == 0 = [s]
      | otherwise =
          let pk = pPart (summandModulus s) p
          in if pk > 1
             then [ s { summandModulus = pk, summandCocycle = map (`mod` pk) (summandCocycle s) } ]
             else []

{-# INLINABLE killCyclicSummand #-}
killCyclicSummand
  :: forall r. Coeff r
  => EMOracle r
  -> SimplicialSet
  -> Reduction r
  -> Int
  -> CyclicSummand
  -> Int
  -> Bool
  -> Bool
  -> (SimplicialSet, Reduction r, [Int], [Int])
killCyclicSummand oracle b redB m summand maxDeg checkD2 runMorse
  | summandModulus summand > 1 && length pfs > 1 =
      goFactors True b redB pfs [] []
  | otherwise =
      let basisM = basisOf (redBot redB) m
          idxOf  = M.fromList (zip basisM [0 :: Int ..])
          modVal = summandModulus summand
          coc    = summandCocycle summand
          cocMap = M.fromList (zip [0 :: Int ..] coc)

          scaleD = if modVal == 0 then redFDenom redB m else 1
          tauOnGmsm = memo1 $ \bGmsm ->
            let fb  = redF redB m (GSimplex bGmsm)
                val = M.foldlWithKey'
                        (\acc g c -> acc + toModPk modVal (scaleIntegerC scaleD c) * (cocMap M.! (idxOf M.! g)))
                        0 fb
            in if modVal > 0 then val `mod` modVal else val

          (fGrp, redFiber) = emCompressed oracle modVal (m - 1) (maxDeg + 1)
          twistFn          = cocycleToTwistingOperator b m modVal tauOnGmsm
          eSpace           = twistedCartesianProduct b fGrp twistFn ("(" ++ ssName b ++ " x_tau " ++ ssName (abSS fGrp) ++ ")")
          redE             = ezTwistedReduction b (abSS fGrp) redB redFiber eSpace
          dimsBefore       = [ length (basisOf (redBot redE) q) | q <- [0 .. maxDeg + 1] ]
      in if not runMorse
         then
           let !_ = if checkD2 then verifyD2 (redBot redE) maxDeg else ()
           in (eSpace, redE, dimsBefore, dimsBefore)
         else
           let morse     = morseReduceEffective (redBot redE) (maxDeg + 1)
               redEMin   = composeReduction redE morse
               dimsAfter = [ length (basisOf (redBot redEMin) q) | q <- [0 .. maxDeg + 1] ]
               !_        = if checkD2 then verifyD2 (redBot redEMin) (maxDeg + 1) else ()
           in (eSpace, redEMin, dimsBefore, dimsAfter)
  where
    pfs = primePowerFactors (summandModulus summand)

    goFactors _ curB curRed [] db da = (curB, curRed, db, da)
    goFactors isFirst curB curRed (pk:rest) _ _ =
      let subS =
            if isFirst
            then summand { summandModulus = pk, summandCocycle = map (`mod` pk) (summandCocycle summand) }
            else
              let (homNow, _) = homologyOf (redBot curRed) m
                  matched = [ x | x <- homSummands homNow, summandModulus x > 1, summandModulus x `mod` pk == 0 ]
              in case matched of
                   (x:_) -> x { summandModulus = pk, summandCocycle = map (`mod` pk) (summandCocycle x) }
                   []    -> error ("Primary factor Z/" ++ show pk ++ " not found in " ++ showHomology homNow)
          (nextB, nextRed, db', da') = killCyclicSummand oracle curB curRed m subS maxDeg checkD2 True
      in goFactors False nextB nextRed rest db' da'

-- | Generic Whitehead tower engine over any coefficient ring Coeff r:
--   r = Int     for exact integral homology
--   r = ZLoc p  for exact p-local Cartan-Morse homology over Z_(p)!
{-# INLINABLE runTowerOver #-}
runTowerOver
  :: forall r. Coeff r
  => Proxy r
  -> SimplicialSet
  -> Int
  -> Int
  -> Maybe Int
  -> Bool
  -> IO ([(Int, HomologyResult)], WhiteheadCertData)
runTowerOver _ x minK maxK mPLocal checkD2 = do
  let oracle  = mkEMOracle @r True
      modeStr = case mPLocal of
        Nothing -> " [entier Z]"
        Just p  -> " [mode " ++ show p ++ "-local sur Z_(" ++ show p ++ ")]"
  printf "=== SSM-Haskell%s : %s (k = %d..%d) ===\n" modeStr (ssName x) minK maxK
  (res, certs) <- go oracle minK x (identityReduction (ssChainCx @r x)) [] []
  pure (res, WhiteheadCertData (ssName x) mPLocal certs)
  where
    go oracle m curSpace curRed acc certAcc
      | m > maxK  = pure (reverse acc, reverse certAcc)
      | otherwise = do
          t0 <- getMonotonicTime
          let (homFull, stageCert, st0) = homologyCertOf (redBot curRed) m
              hom = case mPLocal of
                      Nothing -> homFull
                      Just p  -> HomologyResult (localizeSummands homFull p)
              dims0 = [ length (basisOf (redBot curRed) q) | q <- [0 .. maxK + 1] ]

          (nextSpace, nextRed, dimsBefore, dimsAfter, stFinal) <-
            if m < maxK && not (isZeroHomology hom)
            then do
              let ss = homSummands hom
                  killAll [] cSp cRd db da st = (cSp, cRd, db, da, st)
                  killAll ((idx, s):rest) cSp cRd _ _ st =
                    let (sUse, st') =
                          if idx == 0
                          then (s, st)
                          else
                            let (hn, stN) = homologyOf (redBot cRd) m
                                cand = case mPLocal of
                                         Nothing -> homSummands hn
                                         Just p  -> localizeSummands hn p
                            in (head cand, addStats st stN)
                        isLastKill =
                          m == maxK - 1
                          && null rest
                          && (summandModulus sUse == 0 || length (primePowerFactors (summandModulus sUse)) <= 1)
                        (cSp', cRd', db', da') =
                          killCyclicSummand oracle cSp cRd m sUse maxK (checkD2 && not isLastKill) (not isLastKill)
                    in killAll rest cSp' cRd' db' da' st'
                  (nSp, nRd, db, da, st1) = killAll (zip [0 :: Int ..] ss) curSpace curRed dims0 dims0 st0
                  (hChkRaw, stChk) = homologyOf (redBot nRd) m
                  hChk = case mPLocal of
                           Nothing -> hChkRaw
                           Just p  -> HomologyResult (localizeSummands hChkRaw p)
              if not (isZeroHomology hChk)
                then error ("Failed to kill H_" ++ show m ++ ": " ++ showHomology hChk)
                else pure (nSp, nRd, db, da, addStats st1 stChk)
            else pure (curSpace, curRed, dims0, dims0, st0)

          let !_ = length (showHomology hom) + snfCalls stFinal + elemOps stFinal
          t1 <- getMonotonicTime
          let dt = t1 - t0
          printf "  pi_%d(%s) = %-10s | dims (0..%d): %s -> %s | SNF=%d, ops=%d (%.4fs)\n"
            m (ssName x) (showHomology hom) (maxK + 1)
            (show dimsBefore) (show dimsAfter)
            (snfCalls stFinal) (elemOps stFinal) dt
          go oracle (m + 1) nextSpace nextRed ((m, hom) : acc) (stageCert : certAcc)

whiteheadTower
  :: SimplicialSet
  -> Int
  -> Int
  -> Maybe Int
  -> Bool
  -> IO [(Int, HomologyResult)]
whiteheadTower x minK maxK mPLocal checkD2 =
  fst <$> whiteheadTowerWithCert x minK maxK mPLocal checkD2

-- | Dispatches automatically to Int (integral mode) or ZLoc p (exact p-local mode over Z_(p))!
whiteheadTowerWithCert
  :: SimplicialSet
  -> Int
  -> Int
  -> Maybe Int
  -> Bool
  -> IO ([(Int, HomologyResult)], WhiteheadCertData)
whiteheadTowerWithCert x minK maxK Nothing checkD2 =
  runTowerOver (Proxy @Int) x minK maxK Nothing checkD2
whiteheadTowerWithCert x minK maxK (Just p) checkD2 =
  case someNatVal (fromIntegral p) of
    Just (SomeNat (_ :: Proxy p)) ->
      runTowerOver (Proxy @(ZLoc p)) x minK maxK (Just p) checkD2
    Nothing -> error ("whiteheadTowerWithCert: invalid prime " ++ show p)

-- | End-to-end simplicial + SNF certified Whitehead tower (integral mode):
--   records every twisting cocycle lookup table AND every explicit simplicial
--   chain image g(y) in C_*(X_k) + retraction f(s) so that Lean 4 independently
--   reconstructs X_0, X_1, ... and verifies d^{C_*(X_k)} o g = g o d_hat by `decide`!
whiteheadTowerEndToEnd
  :: SimplicialSet
  -> String       -- ^ Lean expression for X_0 (e.g. "sphere 2")
  -> Int
  -> Int
  -> IO ([(Int, HomologyResult)], EndToEndCertData)
whiteheadTowerEndToEnd x baseLean minK maxK = do
  let oracle = mkEMOracle @Int True
  printf "=== SSM-Haskell [END-TO-END LEAN WITNESS] : %s (k = %d..%d) ===\n" (ssName x) minK maxK
  (res, twistRefs, witnesses) <- go oracle minK 0 x (identityReduction (ssChainCx @Int x)) [] [] []
  -- Read all recorded cocycle tables AFTER all simplicial faces of all witnesses were forced!
  twists <- mapM (\(deg, modV, ref) -> do
    mp <- readIORef ref
    pure (TwistStepData deg modV (M.toList mp))
    ) (reverse twistRefs)
  pure (reverse res, EndToEndCertData (ssName x) baseLean twists (reverse witnesses))
  where
    extractSimpComb :: Comb Int -> [(Gmsm, Int)]
    extractSimpComb c = [ (g, v) | (GSimplex g, v) <- M.toList c, v /= 0 ]

    forceDiffOf :: SimplicialSet -> Int -> [(Gmsm, Int)] -> Int
    forceDiffOf sp deg comb =
      foldl' (\acc (g, _) ->
        foldl' (\a i -> let AbSm d _ = ssFace sp i deg g in a + d) acc [0 .. deg]
      ) 0 comb

    killWithRef
      :: EMOracle Int -> SimplicialSet -> Reduction Int -> Int -> CyclicSummand -> Int -> Bool
      -> IO (SimplicialSet, Reduction Int, [(Int, Int, IORef (M.Map Gmsm Int))])
    killWithRef oracle b redB m summand maxDeg runMorse =
      let pfs = primePowerFactors (summandModulus summand)
      in if summandModulus summand > 1 && length pfs > 1
         then goPfs True b redB pfs []
         else do
           let basisM = basisOf (redBot redB) m
               idxOf  = M.fromList (zip basisM [0 :: Int ..])
               modVal = summandModulus summand
               coc    = summandCocycle summand
               cocMap = M.fromList (zip [0 :: Int ..] coc)
           ref <- newIORef M.empty
           let tauOnGmsm = memo1 $ \bGmsm ->
                 let fb  = redF redB m (GSimplex bGmsm)
                     raw = M.foldlWithKey' (\acc g c -> acc + c * (cocMap M.! (idxOf M.! g))) 0 fb
                     val = if modVal > 0 then raw `mod` modVal else raw
                 in unsafePerformIO $ do
                      if val /= 0 then modifyIORef' ref (M.insert bGmsm val) else pure ()
                      pure val
               (fGrp, redFiber) = emCompressed oracle modVal (m - 1) (maxDeg + 1)
               twistFn          = cocycleToTwistingOperator b m modVal tauOnGmsm
               eSpace           = twistedCartesianProduct b fGrp twistFn ("(" ++ ssName b ++ " x_tau " ++ ssName (abSS fGrp) ++ ")")
               redE             = ezTwistedReduction b (abSS fGrp) redB redFiber eSpace
           if not runMorse
             then pure (eSpace, redE, [(m, modVal, ref)])
             else do
               let morse   = morseReduceEffective (redBot redE) (maxDeg + 1)
                   redEMin = composeReduction redE morse
                   !_      = verifyD2 (redBot redEMin) (maxDeg + 1)
               pure (eSpace, redEMin, [(m, modVal, ref)])
      where
        goPfs _ curB curRed [] accRefs = pure (curB, curRed, accRefs)
        goPfs isFirst curB curRed (pk:rest) accRefs = do
          let subS =
                if isFirst
                then summand { summandModulus = pk, summandCocycle = map (`mod` pk) (summandCocycle summand) }
                else
                  let (homNow, _) = homologyOf (redBot curRed) m
                      matched = [ y | y <- homSummands homNow, summandModulus y > 1, summandModulus y `mod` pk == 0 ]
                  in (head matched) { summandModulus = pk, summandCocycle = map (`mod` pk) (summandCocycle (head matched)) }
          (nb, nr, rs) <- killWithRef oracle curB curRed m subS maxDeg True
          goPfs False nb nr rest (accRefs ++ rs)

    go oracle m stageIdx curSpace curRed resAcc twistAcc witAcc
      | m > maxK  = pure (resAcc, twistAcc, witAcc)
      | otherwise = do
          t0 <- getMonotonicTime
          let (hom, stageCert, st0) = homologyCertOf (redBot curRed) m
              bPrev = if m >= 1 then basisOf (redBot curRed) (m - 1) else []
              bCurr = basisOf (redBot curRed) m
              bNext = basisOf (redBot curRed) (m + 1)
              gPrev = map (extractSimpComb . redG curRed (m - 1)) bPrev
              gCurr = map (extractSimpComb . redG curRed m) bCurr
              gNext = map (extractSimpComb . redG curRed (m + 1)) bNext
              -- Force simplicial boundary on all witness chains so cocycle tables capture every lookup!
              !_    = foldl' (\acc c -> acc + forceDiffOf curSpace m c) 0 gCurr
              !_    = foldl' (\acc c -> acc + forceDiffOf curSpace (m + 1) c) 0 gNext
              currSimps = S.toList (S.fromList [ g | ch <- gCurr, (g, _) <- ch ])
              idxCurr   = M.fromList (zip bCurr [0 :: Int ..])
              dimC      = length bCurr
              fCurrTbl  =
                [ (s, [ M.findWithDefault 0 (bCurr !! j) img | j <- [0 .. dimC - 1] ])
                | s <- currSimps
                , let img = redF curRed m (GSimplex s)
                , let !_ = M.size idxCurr
                ]
              wit = SimplicialWitnessData stageIdx stageCert gPrev gCurr gNext fCurrTbl
              nTermsCurr = sum (map length gCurr)
              nTermsNext = sum (map length gNext)

          (nextIdx, nextSpace, nextRed, newTwists) <-
            if m < maxK && not (isZeroHomology hom)
            then do
              let ss = homSummands hom
                  skipMorseFinal =
                    m == maxK - 1
                    && length ss == 1
                    && (summandModulus (head ss) == 0 || length (primePowerFactors (summandModulus (head ss))) <= 1)
                  killAll [] idxS cSp cRd accT = pure (idxS, cSp, cRd, accT)
                  killAll ((i, s):rest) idxS cSp cRd accT = do
                    let sUse = if i == 0 then s else head (homSummands (fst (homologyOf (redBot cRd) m)))
                    (cSp', cRd', ts) <- killWithRef oracle cSp cRd m sUse maxK (not skipMorseFinal)
                    killAll rest (idxS + length ts) cSp' cRd' (accT ++ ts)
              killAll (zip [0 :: Int ..] ss) stageIdx curSpace curRed []
            else pure (stageIdx, curSpace, curRed, [])

          t1 <- getMonotonicTime
          printf "  pi_%d(%s) = %-10s | witness terms: gCurr=%d, gNext=%d | SNF=%d (%.4fs)\n"
            m (ssName x) (showHomology hom) nTermsCurr nTermsNext (snfCalls st0) (t1 - t0)
          go oracle (m + 1) nextIdx nextSpace nextRed ((m, hom) : resAcc) (reverse newTwists ++ twistAcc) (wit : witAcc)
