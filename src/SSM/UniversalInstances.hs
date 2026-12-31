{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}

{-|
Module      : SSM.UniversalInstances
Description : Concrete executable prototypes of the four non-abelian plug-and-play
              instances of Quantitative Computable Cores (Table 1 of the paper):
                * Instance B: Non-Abelian Groups & Quantitative Dehn Functions
                              (S_4/A_4/S_3 non-abelian extension law beta_N o beta_Q;
                               van Kampen area in F_2, Heisenberg H_3(Z), BS(1,2))
                * Instance C: Finite Sets, Trees & omega-Automata
                              (Pro_C constructive Konig's Lemma on Buchi trap automaton
                               and infinite strip 3-coloring)
                * Instance D: Metric / Banach Spaces & Tao-Kohlenbach Metastability
                              (exact rational proof mining + Krasnoselskii-Mann iteration
                               on an isometric non-contractive rotation in Q^2)
                * Instance E: Commutative Algebra & Quantitative Grobner Bases
                              (exact Buchberger in Q[x,y,z] with grevlex, effective
                               Hilbert Basis stabilization, cofactors & Nullstellensatz)

Every instance encodes its algorithm as an agnostic `FreeEff` program and executes it
through all three plug-and-play handlers (pure / cost / certified [lo, hi] bracket)
from `SSM.UniversalCore`.
-}
module SSM.UniversalInstances
  ( runUniversalInstances
    -- * Instance B: Non-Abelian Groups & Dehn Functions
  , runInstanceB
    -- * Instance C: Finite Sets, Trees & omega-Automata (Konig)
  , runInstanceC
    -- * Instance D: Metric / Banach Spaces & Metastability
  , runInstanceD
    -- * Instance E: Commutative Algebra & Grobner Bases
  , runInstanceE
  ) where

import Data.List (intercalate, permutations, sort, sortBy)
import Data.Map.Strict qualified as M
import Data.Ord (Down (..), comparing)
import Data.Ratio (denominator, numerator, (%))
import GHC.Clock (getMonotonicTime)
import SSM.MonadStack (FreeEff (..))
import SSM.UniversalCore
import Text.Printf (printf)

-- ===========================================================================
-- INSTANCE B: Non-Abelian Combinatorial Group Theory & Dehn Functions
-- Core: Grp_fin -> Grp
-- ===========================================================================

-- | Permutation on {0..n-1} represented as image list.
type Perm = [Int]

permId :: Int -> Perm
permId n = [0 .. n - 1]

permMul :: Perm -> Perm -> Perm
permMul p q = [ p !! (q !! i) | i <- [0 .. length p - 1] ]

permParity :: Perm -> Int
permParity p =
  let invs = length [ () | (i, a) <- zip [0 :: Int ..] p
                         , (j, b) <- zip [0 :: Int ..] p
                         , i < j, a > b ]
  in invs `mod` 2

allS4, allA4, allS3 :: [Perm]
allS4 = sort (permutations [0, 1, 2, 3])
allA4 = filter (\p -> permParity p == 0) allS4
allS3 = sort (permutations [0, 1, 2])

isNonAbelian :: Eq a => (a -> a -> a) -> [a] -> Bool
isNonAbelian mul elems = or [ mul a b /= mul b a | a <- elems, b <- elems ]

isGroupHom :: Eq b => (a -> a -> a) -> (b -> b -> b) -> [a] -> (a -> b) -> Bool
isGroupHom mulA mulB elems f =
  and [ f (mulA x y) == mulB (f x) (f y) | x <- elems, y <- elems ]

-- | Tagged elements of the non-abelian short exact sequence
--   1 -> N -> G -> Q -> 1:
--     Stage 0: 1 -> A_4 -> S_4 -> Z/2 -> 1   (orders 12, 24, 2 -- non-abelian!)
--     Stage 1: 1 -> S_3 -> S_3 -> 1   -> 1   (orders 6, 6, 1   -- non-abelian!)
--     Stage >=2: 1 -> 1 -> 1 -> 1 -> 1
data GrpElem
  = ES4 Perm
  | ES3 Perm
  | EZ2 Int
  | EOne
  deriving (Eq, Ord, Show)

mulGrp :: GrpElem -> GrpElem -> GrpElem
mulGrp (ES4 a) (ES4 b) = ES4 (permMul a b)
mulGrp (ES3 a) (ES3 b) = ES3 (permMul a b)
mulGrp (EZ2 a) (EZ2 b) = EZ2 ((a + b) `mod` 2)
mulGrp EOne    EOne    = EOne
mulGrp x       y       = error ("mulGrp: mismatched stage " ++ show (x, y))

-- | Non-abelian direct systems N, G, Q.
sysNonAbN, sysNonAbG, sysNonAbQ :: SetDirectSystem GrpElem
sysNonAbN = SetDirectSystem
  { sdsName = "N (A_4 -> S_3 -> 1)"
  , sdsObj  = \case
      0 -> map ES4 allA4
      1 -> map ES3 allS3
      _ -> [EOne]
  , sdsMap  = \case
      0 -> \_ -> ES3 (permId 3)
      _ -> \_ -> EOne
  }

sysNonAbG = SetDirectSystem
  { sdsName = "G (S_4 -> S_3 -> 1)"
  , sdsObj  = \case
      0 -> map ES4 allS4
      1 -> map ES3 allS3
      _ -> [EOne]
  , sdsMap  = \case
      0 -> \(ES4 p) ->
             if permParity p == 1
               then ES3 [1, 0, 2] -- transposition (0 1) in S_3, order 2
               else ES3 (permId 3)
      _ -> \_ -> EOne
  }

sysNonAbQ = SetDirectSystem
  { sdsName = "Q (Z/2 -> 1 -> 1)"
  , sdsObj  = \case
      0 -> [EZ2 0, EZ2 1]
      _ -> [EOne]
  , sdsMap  = \_ _ -> EOne
  }

-- | FreeEff operations for quantitative van Kampen / Dehn word-problem reduction.
data Letter = LPos !Char | LNeg !Char
  deriving (Eq, Ord)

instance Show Letter where
  show (LPos c) = [c]
  show (LNeg c) = c : "^-1"

invLetter :: Letter -> Letter
invLetter (LPos c) = LNeg c
invLetter (LNeg c) = LPos c

invWord :: [Letter] -> [Letter]
invWord = reverse . map invLetter

powWord :: Int -> [Letter] -> [Letter]
powWord k w
  | k >= 0    = concat (replicate k w)
  | otherwise = concat (replicate (-k) (invWord w))

commWord :: [Letter] -> [Letter] -> [Letter]
commWord u v = u ++ v ++ invWord u ++ invWord v

-- | Algebraic effect signature for a single Dehn-rewriting solver step.
data DehnOp r where
  OpFreeReduce       :: [Letter] -> DehnOp ([Letter], Int)
  OpHeisenbergReduce :: [Letter] -> DehnOp ([Letter], Int)
  OpBS12Reduce       :: [Letter] -> DehnOp ([Letter], Int)

-- | Free cancellation in F_2: returns (reduced word, number of cancellations).
freeReduceWord :: [Letter] -> ([Letter], Int)
freeReduceWord = go [] 0
  where
    go stk !cnt [] = (reverse stk, cnt)
    go (t:ts) !cnt (x:xs) | t == invLetter x = go ts (cnt + 1) xs
    go stk !cnt (x:xs) = go (x:stk) cnt xs

-- | Exact relator-by-relator van Kampen rewriting in the discrete Heisenberg group
--   H_3(Z) = <x, y, z | [x,y] = z, [x,z] = 1, [y,z] = 1>.
--   Every commutation (y^{+-1} x^{+-1} -> x^{+-1} y^{+-1} z^{+-1}, z^{+-1} x^{+-1},
--   z^{+-1} y^{+-1}) consumes exactly ONE 2-cell relator of the presentation.
--   Returns (normal form x^a y^b z^c, exact van Kampen relator area).
heisenbergReduce :: [Letter] -> ([Letter], Int)
heisenbergReduce w0 =
  let (w1, area1) = pushAllX w0 0
      (w2, area2) = pushAllY w1 0
      (w3, _)     = freeReduceWord w2
  in (w3, area1 + area2)
  where
    isX (LPos 'x') = True; isX (LNeg 'x') = True; isX _ = False
    isY (LPos 'y') = True; isY (LNeg 'y') = True; isY _ = False
    isZ (LPos 'z') = True; isZ (LNeg 'z') = True; isZ _ = False

    -- Push every x^{+-1} to the left of all y^{+-1}, z^{+-1}, tracking exact relator moves.
    pushAllX ws !acc =
      case stepX ws of
        Nothing       -> (ws, acc)
        Just (ws', d) -> pushAllX ws' (acc + d)

    stepX [] = Nothing
    stepX (a:b:rest)
      | a == invLetter b = Just (rest, 0)
      | isY a && isX b =
          let zSign = case (a, b) of
                        (LPos 'y', LPos 'x') -> LPos 'z'  -- y x = x y z
                        (LPos 'y', LNeg 'x') -> LNeg 'z'  -- y x^-1 = x^-1 y z^-1
                        (LNeg 'y', LPos 'x') -> LNeg 'z'  -- y^-1 x = x y^-1 z^-1
                        _                    -> LPos 'z'  -- y^-1 x^-1 = x^-1 y^-1 z
          in Just (b : a : zSign : rest, 1)
      | isZ a && isX b = Just (b : a : rest, 1)
      | otherwise = case stepX (b:rest) of
                      Nothing      -> Nothing
                      Just (r', d) -> Just (a : r', d)
    stepX [_] = Nothing

    -- Push every y^{+-1} to the left of all z^{+-1}.
    pushAllY ws !acc =
      case stepY ws of
        Nothing       -> (ws, acc)
        Just (ws', d) -> pushAllY ws' (acc + d)

    stepY [] = Nothing
    stepY (a:b:rest)
      | a == invLetter b = Just (rest, 0)
      | isZ a && isY b   = Just (b : a : rest, 1)
      | otherwise = case stepY (b:rest) of
                      Nothing      -> Nothing
                      Just (r', d) -> Just (a : r', d)
    stepY [_] = Nothing

-- | Exact relator-by-relator rewriting in Baumslag-Solitar BS(1,2) = <a, t | t a t^-1 = a^2>.
--   Each rule t a -> a^2 t and t a^-1 -> a^-2 t applies ONE relator cell.
--   On V_k = [t^k a t^-k, a] (length 4k + 4), exact area is 2*(2^k - 1) = Theta(2^k)!
bs12Reduce :: [Letter] -> ([Letter], Int)
bs12Reduce w0 = go w0 0
  where
    go ws !acc =
      case step ws of
        Nothing       -> (ws, acc)
        Just (ws', d) -> go ws' (acc + d)

    step [] = Nothing
    step (a:b:rest)
      | a == invLetter b = Just (rest, 0)
      | a == LPos 't' && b == LPos 'a' = Just (LPos 'a' : LPos 'a' : LPos 't' : rest, 1)
      | a == LPos 't' && b == LNeg 'a' = Just (LNeg 'a' : LNeg 'a' : LPos 't' : rest, 1)
      | otherwise = case step (b:rest) of
                      Nothing      -> Nothing
                      Just (r', d) -> Just (a : r', d)
    step [_] = Nothing

dehnHandlers :: HandlerTriple DehnOp
dehnHandlers = HandlerTriple
  { hPure = \case
      OpFreeReduce w       -> pure (freeReduceWord w)
      OpHeisenbergReduce w -> pure (heisenbergReduce w)
      OpBS12Reduce w       -> pure (bs12Reduce w)
  , hCost = \case
      OpFreeReduce w ->
        let r@(_, c) = freeReduceWord w
        in CostM (r, UniversalCost c 1 (length w))
      OpHeisenbergReduce w ->
        let r@(_, c) = heisenbergReduce w
        in CostM (r, UniversalCost c 1 (length w))
      OpBS12Reduce w ->
        let r@(_, c) = bs12Reduce w
        in CostM (r, UniversalCost c 1 (length w))
  , hBracket = \case
      OpFreeReduce w ->
        let r = freeReduceWord w
            n = length w
        in BracketM (r, UniversalBracket 0 (n `div` 2) 0 n)
      OpHeisenbergReduce w ->
        let r = heisenbergReduce w
            n = length w
            -- Known cubic Dehn upper bound O(n^3) for nilpotent class-2 H_3(Z)
        in BracketM (r, UniversalBracket 0 (n * n * n) 0 n)
      OpBS12Reduce w ->
        let r = bs12Reduce w
            n = length w
            k = max 1 ((n - 4) `div` 4)
            hi = 2 * ((2 :: Int) ^ k) + n
        in BracketM (r, UniversalBracket 0 hi 0 n)
  }

runInstanceB :: IO Bool
runInstanceB = do
  putStrLn "======================================================================"
  putStrLn "INSTANCE B: Non-Abelian Groups & Quantitative Dehn Functions (Grp_fin)"
  putStrLn "======================================================================"

  -- B1: Non-abelian short exact sequence 1 -> N -> G -> Q -> 1
  let nonAbCheck = isNonAbelian permMul allA4 && isNonAbelian permMul allS4 && isNonAbelian permMul allS3
      homG01     = isGroupHom mulGrp mulGrp (sdsObj sysNonAbG 0) (sdsMap sysNonAbG 0)
      sigN       = calcShift 2 1 "sigma_N"
      sigQ       = calcShift 1 1 "sigma_Q"
      sigSync    = calcSyncU sigN sigQ
      sigExt     = calcExtCompU sigN sigQ
      (okN, _)      = checkSetCalc sysNonAbN sigN 3
      (okQ, _)      = checkSetCalc sysNonAbQ sigQ 3
      (okSync, ce)  = checkSetCalc sysNonAbG sigSync 3
      (okExt, _)    = checkSetCalc sysNonAbG sigExt 3

  printf "  [B1] Non-abelian SES: 1 -> A_4 -> S_4 -> Z/2 -> 1  ==>  1 -> S_3 -> S_3 -> 1 -> 1\n"
  printf "       Non-abelian(A_4, S_4, S_3) = %s | Homomorphism phi^G_{0,1} = %s\n"
         (show nonAbCheck) (show homG01)
  printf "       IsSetCalc(N, sigma_N) = %s | IsSetCalc(Q, sigma_Q) = %s\n" (show okN) (show okQ)
  printf "       Naive max-sync (beta(0)=%d) on G : %s  (%d violations, e.g. %s)\n"
         (calcBeta sigSync 0) (show okSync) (length ce)
         (case ce of ((j, x, y, m):_) -> printf "j=%d, m=%d: %s vs %s" j m (show x) (show y); [] -> "none")
  printf "       Theorem 2.7 extComp (beta(0)=%d) on G : %s  (0 violations!)\n\n"
         (calcBeta sigExt 0) (show okExt)

  -- B2: Quantitative Dehn functions via FreeEff + 3 handlers
  printf "  [B2] Quantitative Dehn functions (word problem N_ex via FreeEff + 3 handlers):\n"

  -- Free group F_2: linear
  let f2Word k = powWord k [LPos 'a', LPos 'b'] ++ powWord k [LNeg 'b', LNeg 'a']
      f2Prog   = EffCall (OpFreeReduce (f2Word 20)) EffPure
      ((f2Res, f2Area), _f2Cost, f2Brk, f2Ok) = runWithAllHandlers dehnHandlers f2Prog
  printf "       * F_2 (hyperbolic, linear):  len=%d -> reduced=%s, area=%d, bracket=[%d,%d], ok=%s\n"
         (length (f2Word 20)) (show f2Res) f2Area (ubLoSteps f2Brk) (ubHiSteps f2Brk) (show (f2Ok && null f2Res))

  -- Heisenberg H_3(Z): cubic on U_k = [[x^k, y^k], x^k]
  let heisWord k = commWord (commWord (powWord k [LPos 'x']) (powWord k [LPos 'y'])) (powWord k [LPos 'x'])
      heisRows =
        [ let w = heisWord k
              ((res, area), cost, brk, ok) = runWithAllHandlers dehnHandlers (EffCall (OpHeisenbergReduce w) EffPure)
          in (k, length w, area, null res && ok && ucSteps cost == area, brk)
        | k <- [1 .. 6]
        ]
  printf "       * H_3(Z) (nilpotent, CUBIC Theta(k^3)) on U_k = [[x^k, y^k], x^k]:\n"
  mapM_ (\(k, len, area, ok, brk) ->
           printf "           k=%d  len=%2d  van Kampen area=%4d  (area/k^3=%5.2f)  bracket=[%d,%d]  ok=%s\n"
                  k len area (fromIntegral area / fromIntegral (k * k * k) :: Double)
                  (ubLoSteps brk) (ubHiSteps brk) (show ok))
        heisRows

  -- Baumslag-Solitar BS(1,2): exponential on V_k = [t^k a t^-k, a]
  let bsWord k =
        let conjA  = powWord k [LPos 't'] ++ [LPos 'a'] ++ powWord k [LNeg 't']
            conjAi = powWord k [LPos 't'] ++ [LNeg 'a'] ++ powWord k [LNeg 't']
        in conjA ++ [LPos 'a'] ++ conjAi ++ [LNeg 'a']
      bsRows =
        [ let w = bsWord k
              ((res, area), cost, brk, ok) = runWithAllHandlers dehnHandlers (EffCall (OpBS12Reduce w) EffPure)
          in (k, length w, area, null res && ok && ucSteps cost == area, brk)
        | k <- [1 .. 8]
        ]
  printf "       * BS(1,2) (EXPONENTIAL 2*(2^k-1)) on V_k = [t^k a t^-k, a]:\n"
  mapM_ (\(k, len, area, ok, brk) ->
           printf "           k=%d  len=%2d  van Kampen area=%4d  (2*(2^k-1)=%4d)  bracket=[%d,%d]  ok=%s\n"
                  k len area (2 * ((2 :: Int) ^ k - 1)) (ubLoSteps brk) (ubHiSteps brk) (show ok))
        bsRows
  putStrLn ""

  let allOk = nonAbCheck && homG01 && okN && okQ && not okSync && okExt
              && f2Ok && null f2Res
              && all (\(_, _, _, ok, _) -> ok) heisRows
              && all (\(_, _, _, ok, _) -> ok) bsRows
              && all (\(_, _, area, _, _) -> area > 0) heisRows
              && all (\(k, _, area, _, _) -> area == 2 * ((2 :: Int) ^ k - 1)) bsRows
  pure allOk

-- ===========================================================================
-- INSTANCE C: Finite Sets, Trees & omega-Automata (Pro_C Constructive Konig)
-- Core: FinSet -> Set
-- ===========================================================================

-- | States of a Buchi omega-automaton with dead-end traps of depth `trapDepth`.
data AutoState
  = Live0
  | Live1       -- ^ Buchi accepting state
  | Trap !Int   -- ^ Trap 1 -> Trap 2 -> ... -> Trap d -> DEAD!
  deriving (Eq, Ord, Show)

autoNext :: Int -> AutoState -> [AutoState]
autoNext trapDepth = \case
  Live0  -> [Live1, Trap 1]
  Live1  -> [Live0]
  Trap k -> if k < trapDepth then [Trap (k + 1)] else []

-- | Inverse system P_n = valid runs of length (n+1) starting at Live0.
buchiInverseSystem :: Int -> SetInverseSystem [AutoState]
buchiInverseSystem trapDepth = SetInverseSystem
  { sisName = "Buchi(trapDepth=" ++ show trapDepth ++ ")"
  , sisObj  = runsOfLen
  , sisProj = \_ run -> init run
  }
  where
    runsOfLen 0 = [[Live0]]
    runsOfLen n =
      [ r ++ [nxt]
      | r <- runsOfLen (n - 1)
      , nxt <- autoNext trapDepth (last r)
      ]

-- | Infinite strip-graph 3-coloring with genuine depth-2 dead-end colorings:
--   Column n has 2 adjacent vertices (n,0), (n,1) colored in {0,1,2} (c0 /= c1).
--   * At n = 0 (mod 3): free ladder edges (n-1,0)-(n,0) and (n-1,1)-(n,1) allow
--     branching into color-2 trap colorings (e.g. (0,2)).
--   * At n = 1 (mod 3): crossed diagonals (n-1,0)-(n,1) and (n-1,1)-(n,0) force
--     (c0,c1) -> (c1,c0), so traps STAY ALIVE at lookahead +1!
--   * At n = 2 (mod 3): crossed diagonals PLUS a pre-colored pin vertex (color 2)
--     adjacent to (n,0) and (n,1) kills every trap carrying color 2 at lookahead +2!
type StripCol = (Int, Int)

stripColors :: [StripCol]
stripColors = [ (a, b) | a <- [0, 1, 2], b <- [0, 1, 2], a /= b ]

stripInverseSystem :: SetInverseSystem [StripCol]
stripInverseSystem = SetInverseSystem
  { sisName = "InfiniteStrip3Coloring"
  , sisObj  = colsOfLen
  , sisProj = \_ xs -> init xs
  }
  where
    colsOfLen 0 = [ [(0, 1)], [(0, 2)] ]
    colsOfLen n =
      [ r ++ [(d0, d1)]
      | r <- colsOfLen (n - 1)
      , let (c0, c1) = last r
      , (d0, d1) <- stripColors
      , d0 /= c0, d1 /= c1
      , case n `mod` 3 of
          1 -> d0 == c1 && d1 == c0                             -- crossed diagonals
          2 -> d0 == c1 && d1 == c0 && d0 /= 2 && d1 /= 2       -- crossed + pin(2)
          _ -> True                                             -- free ladder step
      ]

data KonigOp r where
  OpCheckML  :: Eq a => SetInverseSystem a -> Calc -> Int -> KonigOp Bool
  OpExtract  :: Eq a => SetInverseSystem a -> (Int -> Int) -> a -> Int -> KonigOp [a]

konigHandlers :: HandlerTriple KonigOp
konigHandlers = HandlerTriple
  { hPure = \case
      OpCheckML sys sig m    -> pure (checkSetMLCalc sys sig m)
      OpExtract sys b v0 dep -> pure (konigBranch sys b v0 dep)
  , hCost = \case
      OpCheckML sys sig m ->
        let ok = checkSetMLCalc sys sig m
            st = sum [ length (sisObj sys k) | k <- [0 .. m] ]
        in CostM (ok, UniversalCost st 1 m)
      OpExtract sys b v0 dep ->
        let br = konigBranch sys b v0 dep
            ks = [ konigThresholds b n | n <- [0 .. dep] ]
            st = sum [ length (sisObj sys k) | k <- ks ]
        in CostM (br, UniversalCost st 1 (last ks))
  , hBracket = \case
      OpCheckML sys sig m ->
        let ok = checkSetMLCalc sys sig m
            hi = sum [ length (sisObj sys k) | k <- [0 .. m] ]
        in BracketM (ok, UniversalBracket 0 hi 0 m)
      OpExtract sys b v0 dep ->
        let br = konigBranch sys b v0 dep
            ks = [ konigThresholds b n | n <- [0 .. dep] ]
            hi = sum [ length (sisObj sys k) | k <- ks ]
        in BracketM (br, UniversalBracket (dep + 1) hi dep (last ks))
  }

isCoherentBranch :: Eq a => SetInverseSystem a -> [a] -> Bool
isCoherentBranch sys br =
  and [ sisProj sys n (br !! (n + 1)) == br !! n | n <- [0 .. length br - 2] ]

runInstanceC :: IO Bool
runInstanceC = do
  putStrLn "======================================================================"
  putStrLn "INSTANCE C: Finite Sets, Trees & omega-Automata (Pro_C Konig's Lemma)"
  putStrLn "======================================================================"

  -- C1: Buchi automaton with trapDepth = 3
  let trapD   = 3
      bSys    = buchiInverseSystem trapD
      sigBad  = calcShift 0 1 "beta(n)=n+1"
      sigGood = calcShift 0 trapD ("beta(n)=n+" ++ show trapD)
      progC1  = do
        mlBad  <- EffCall (OpCheckML bSys sigBad 8) EffPure
        mlGood <- EffCall (OpCheckML bSys sigGood 8) EffPure
        let v0 = head (sisObj bSys (calcBeta sigGood 0))
        br     <- EffCall (OpExtract bSys (calcBeta sigGood) v0 10) EffPure
        pure (mlBad, mlGood, br)
      ((mlBad, mlGood, br), cost1, brk1, ok1) = runWithAllHandlers konigHandlers progC1
      coh1    = isCoherentBranch bSys br
      buchiOk = length (filter (== Live1) (last br)) >= 5

  printf "  [C1] Buchi omega-automaton with dead-end traps of depth %d:\n" trapD
  printf "       Naive lookahead beta(n)=n+1 : IsSetMLCalc = %s (traps survive!)\n" (show mlBad)
  printf "       Exact lookahead beta(n)=n+%d : IsSetMLCalc = %s\n" trapD (show mlGood)
  printf "       Konig extracted run (len %d): %s\n" (length (last br)) (show (last br))
  printf "       Coherent pi_n(x_{n+1})=x_n : %s | Buchi visits Live1 %d times\n"
         (show coh1) (length (filter (== Live1) (last br)))
  printf "       Handlers: steps=%d, bracket=[%d,%d], ok=%s\n\n"
         (ucSteps cost1) (ubLoSteps brk1) (ubHiSteps brk1) (show ok1)

  -- C2: Infinite strip 3-coloring
  let sSys     = stripInverseSystem
      sigSBad  = calcShift 0 1 "beta(n)=n+1"
      sigSGood = calcShift 0 2 "beta(n)=n+2"
      progC2   = do
        sBad  <- EffCall (OpCheckML sSys sigSBad 7) EffPure
        sGood <- EffCall (OpCheckML sSys sigSGood 7) EffPure
        let v0 = head (sisObj sSys (calcBeta sigSGood 0))
        sBr   <- EffCall (OpExtract sSys (calcBeta sigSGood) v0 8) EffPure
        pure (sBad, sGood, sBr)
      ((sBad, sGood, sBr), cost2, brk2, ok2) = runWithAllHandlers konigHandlers progC2
      coh2     = isCoherentBranch sSys sBr

  printf "  [C2] Infinite strip-graph 3-coloring (periodic bottleneck traps):\n"
  printf "       Naive lookahead beta(n)=n+1 : IsSetMLCalc = %s\n" (show sBad)
  printf "       Exact lookahead beta(n)=n+2 : IsSetMLCalc = %s\n" (show sGood)
  printf "       Konig 3-coloring (depth 8)  : %s\n" (show (last sBr))
  printf "       Coherent pi_n(x_{n+1})=x_n : %s | steps=%d, bracket=[%d,%d], ok=%s\n\n"
         (show coh2) (ucSteps cost2) (ubLoSteps brk2) (ubHiSteps brk2) (show ok2)

  pure (not mlBad && mlGood && coh1 && buchiOk && ok1 && not sBad && sGood && coh2 && ok2)

-- ===========================================================================
-- INSTANCE D: Metric / Banach Spaces & Tao-Kohlenbach Metastability (Exact Q)
-- Core: Met_fin -> Met_comp
-- ===========================================================================

-- | Exact Dialectica metastability upper bound Phi(k, g) = g_tilde^{(k)}(0)
--   from Tao's finite convergence principle / Kohlenbach's proof mining.
metastabilityBound :: Int -> (Int -> Int) -> Int
metastabilityBound k g = iterate (\n -> max n (g n)) 0 !! k

-- | Search constructively for the minimal N <= Phi(k, g) certifying
--   forall i, j in [N, g(N)], |a_i - a_j| < 1/k.
findMetastableN :: (Int -> Rational) -> Int -> (Int -> Int) -> (Int, Int, Int)
findMetastableN seqQ k g =
  let eps   = 1 % toInteger k
      phi   = metastabilityBound k g
      go !n !checks
        | n > phi   = error "findMetastableN: Tao-Kohlenbach bound violated!"
        | otherwise =
            let end = max n (g n)
                vals = [ seqQ i | i <- [n .. end] ]
                spread = maximum vals - minimum vals
                checks' = checks + (end - n + 1)
            in if spread < eps
                 then (n, checks', phi)
                 else go (n + 1) checks'
  in go 0 0

type Pt2 = (Rational, Rational)

distInf :: Pt2 -> Pt2 -> Rational
distInf (x1, y1) (x2, y2) = max (abs (x1 - x2)) (abs (y1 - y2))

-- | Isometric 90-degree rotation around (1/2, 1/2): L = 1 (NOT a contraction!).
rot90 :: Pt2 -> Pt2
rot90 (x, y) = (1 - y, x)

-- | Krasnoselskii-Mann iteration x_{n+1} = (1/2) x_n + (1/2) R(x_n).
kmStep :: Pt2 -> Pt2
kmStep p@(x, y) =
  let (rx, ry) = rot90 p
  in ((x + rx) / 2, (y + ry) / 2)

-- | Run Krasnoselskii-Mann until exact rational defect ||x_n - R(x_n)||_inf < eps.
kmSolve :: Pt2 -> Rational -> (Int, Pt2, Rational)
kmSolve p0 eps = go 0 p0
  where
    go !n p =
      let def = distInf p (rot90 p)
      in if def < eps
           then (n, p, def)
           else go (n + 1) (kmStep p)

data MetricOp r where
  OpMetastable :: (Int -> Rational) -> Int -> (Int -> Int) -> MetricOp (Int, Int)
  OpKrasMann   :: Pt2 -> Rational -> MetricOp (Int, Pt2, Rational)

metricHandlers :: HandlerTriple MetricOp
metricHandlers = HandlerTriple
  { hPure = \case
      OpMetastable sq k g ->
        let (n, _, phi) = findMetastableN sq k g
        in pure (n, phi)
      OpKrasMann p0 eps -> pure (kmSolve p0 eps)
  , hCost = \case
      OpMetastable sq k g ->
        let (n, _, phi) = findMetastableN sq k g
        in CostM ((n, phi), UniversalCost (n + 1) 1 phi)
      OpKrasMann p0 eps ->
        let res@(n, _, _) = kmSolve p0 eps
        in CostM (res, UniversalCost n 1 n)
  , hBracket = \case
      OpMetastable sq k g ->
        let (n, _, phi) = findMetastableN sq k g
        in BracketM ((n, phi), UniversalBracket 1 (phi + 1) 0 phi)
      OpKrasMann p0 eps ->
        let res@(_, _, _) = kmSolve p0 eps
            -- Exact analytical upper bound: ||x_n - p*||_2 = 2^(-n/2) * ||x_0 - p*||_2
            -- so ||x_n - R(x_n)||_inf <= 2 * 2^(-n/2) < eps for n >= 2*ceil(log2(2/eps)) + 2.
            invE = ceiling (2 / eps) :: Int
            hiN  = 2 * ceiling (logBase (2 :: Double) (fromIntegral (max 2 invE))) + 4
        in BracketM (res, UniversalBracket 0 hiN 0 hiN)
  }

showRat :: Rational -> String
showRat r = show (numerator r) ++ "/" ++ show (denominator r)

runInstanceD :: IO Bool
runInstanceD = do
  putStrLn "======================================================================"
  putStrLn "INSTANCE D: Metric / Banach Spaces & Tao-Kohlenbach Metastability (Q)"
  putStrLn "======================================================================"

  -- D1: Tao's Finite Convergence Principle on bounded monotone sequence a_n = 1 - 1/(n+1)
  let seqHarm n = 1 - (1 % toInteger (n + 1))
      casesD1 =
        [ ("g(n)=2n+3, eps=1/4",  4, \n -> 2 * n + 3)
        , ("g(n)=2n+3, eps=1/8",  8, \n -> 2 * n + 3)
        , ("g(n)=n^2+2, eps=1/3", 3, \n -> n * n + 2)
        ]
  printf "  [D1] Tao-Kohlenbach metastability on a_n = 1 - 1/(n+1) in [0,1] (exact Q):\n"
  d1Oks <- mapM (\(lbl, k, g) -> do
    let ((nWit, phi), _cost, brk, ok) = runWithAllHandlers metricHandlers (EffCall (OpMetastable seqHarm k g) EffPure)
        end = g nWit
        spread = seqHarm end - seqHarm nWit
        cert = spread < (1 % toInteger k) && nWit <= phi
    printf "       * %-20s: witness N=%2d <= Phi(k,g)=%4d | spread=%-8s < 1/%d | bracket=[%d,%d] ok=%s\n"
           lbl nWit phi (showRat spread) k (ubLoSteps brk) (ubHiSteps brk) (show (ok && cert))
    pure (ok && cert)) casesD1

  -- D2: Krasnoselskii-Mann on isometric rotation R(x,y) = (1-y, x) (L=1, non-contractive!)
  let picardDef = distInf (0, 0) (rot90 (0, 0))
      epsList   = [1 % 4, 1 % 16, 1 % 64, 1 % 256, 1 % 1024]
  printf "\n  [D2] Krasnoselskii-Mann on isometric rotation R(x,y)=(1-y, x) in Q^2 (L=1):\n"
  printf "       Pure Picard iteration R^n(0,0) NEVER converges (defect stays %s forever).\n" (showRat picardDef)
  d2Oks <- mapM (\eps -> do
    let ((n, pt, def), cost, brk, ok) = runWithAllHandlers metricHandlers (EffCall (OpKrasMann (0, 0) eps) EffPure)
        fpDist = distInf pt (1 % 2, 1 % 2)
        cert   = def < eps && fpDist < eps
    printf "       * eps=%-6s -> N=%2d steps | ||x_N - R(x_N)||_inf=%-8s | ||x_N - p*||_inf=%-8s | bracket=[%d,%d] ok=%s\n"
           (showRat eps) n (showRat def) (showRat fpDist) (ubLoSteps brk) (ubHiSteps brk) (show (ok && cert))
    pure (ok && cert && ucSteps cost == n)) epsList
  putStrLn ""

  pure (and d1Oks && and d2Oks)

-- ===========================================================================
-- INSTANCE E: Commutative Algebra & Quantitative Grobner Bases over Q[x,y,z]
-- Core: Poly_{<=d}(Q) -> Q[x,y,z]
-- ===========================================================================

-- | Exponent vector [ex, ey, ez] with grevlex total monomial order.
newtype Monom = Monom { unMonom :: [Int] }
  deriving (Eq)

monDeg :: Monom -> Int
monDeg (Monom es) = sum es

monMul :: Monom -> Monom -> Monom
monMul (Monom a) (Monom b) = Monom (zipWith (+) a b)

monDivides :: Monom -> Monom -> Bool
monDivides (Monom a) (Monom b) = and (zipWith (<=) a b)

monDiv :: Monom -> Monom -> Monom
monDiv (Monom a) (Monom b) = Monom (zipWith (-) a b)

monLcm :: Monom -> Monom -> Monom
monLcm (Monom a) (Monom b) = Monom (zipWith max a b)

-- | Graded reverse lexicographic order (grevlex):
--   higher total degree is larger; ties broken by smaller last differing exponent.
instance Ord Monom where
  compare m1@(Monom a) m2@(Monom b) =
    case compare (monDeg m1) (monDeg m2) of
      EQ -> go (reverse a) (reverse b)
      c  -> c
    where
      go [] []         = EQ
      go (u:us) (v:vs) = case compare v u of
                           EQ -> go us vs
                           c  -> c
      go _ _           = EQ

-- | Sparse canonical multivariate polynomial in Q[x,y,z] (no zero entries).
newtype Poly = Poly (M.Map Monom Rational)
  deriving (Eq)

polyZero :: Poly
polyZero = Poly M.empty

polyIsZero :: Poly -> Bool
polyIsZero (Poly m) = M.null m

polyClean :: M.Map Monom Rational -> Poly
polyClean = Poly . M.filter (/= 0)

polyTerm :: Rational -> [Int] -> Poly
polyTerm 0 _  = polyZero
polyTerm c es = Poly (M.singleton (Monom es) c)

polyConst :: Rational -> Poly
polyConst c = polyTerm c [0, 0, 0]

polyAdd :: Poly -> Poly -> Poly
polyAdd (Poly a) (Poly b) = polyClean (M.unionWith (+) a b)

polySub :: Poly -> Poly -> Poly
polySub (Poly a) (Poly b) = polyClean (M.unionWith (+) a (M.map negate b))

polyScale :: Rational -> Poly -> Poly
polyScale 0 _        = polyZero
polyScale c (Poly a) = Poly (M.map (* c) a)

polyMulTerm :: Monom -> Rational -> Poly -> Poly
polyMulTerm _ 0 _        = polyZero
polyMulTerm m c (Poly a) =
  Poly (M.fromList [ (monMul m k, c * v) | (k, v) <- M.toList a ])

polyMul :: Poly -> Poly -> Poly
polyMul (Poly a) (Poly b) =
  polyClean $ M.fromListWith (+)
    [ (monMul m1 m2, c1 * c2)
    | (m1, c1) <- M.toList a
    , (m2, c2) <- M.toList b
    ]

polyDeg :: Poly -> Int
polyDeg (Poly m)
  | M.null m  = 0
  | otherwise = maximum (map monDeg (M.keys m))

-- | Leading term (monomial, coefficient) under grevlex.
polyLT :: Poly -> (Monom, Rational)
polyLT (Poly m) = M.findMax m

polyMonic :: Poly -> Poly
polyMonic p
  | polyIsZero p = p
  | otherwise    = let (_, lc) = polyLT p in polyScale (1 / lc) p

showPoly :: Poly -> String
showPoly (Poly m)
  | M.null m  = "0"
  | otherwise =
      let terms = sortBy (comparing (Down . fst)) (M.toList m)
      in intercalate " + " (map showTerm terms)
  where
    varNames = ["x", "y", "z"]
    showMon (Monom es) =
      concat [ if e == 0 then ""
               else if e == 1 then v
               else v ++ "^" ++ show e
             | (v, e) <- zip varNames es ]
    showTerm (mon, c) =
      let ms = showMon mon
          cs = if denominator c == 1 then show (numerator c) else showRat c
      in if null ms then cs
         else if c == 1 then ms
         else if c == -1 then "-" ++ ms
         else cs ++ "*" ++ ms

-- | S-polynomial of two nonzero polynomials.
sPoly :: Poly -> Poly -> Poly
sPoly f g =
  let (lmF, lcF) = polyLT f
      (lmG, lcG) = polyLT g
      l          = monLcm lmF lmG
      t1         = polyMulTerm (monDiv l lmF) (1 / lcF) f
      t2         = polyMulTerm (monDiv l lmG) (1 / lcG) g
  in polySub t1 t2

-- | Exact multivariate division with cofactor tracking:
--   returns (quotients q_i, remainder r, number of reduction steps)
--   guaranteeing f == sum(q_i * g_i) + r.
polyDivMod :: Poly -> [Poly] -> ([Poly], Poly, Int)
polyDivMod f0 gs = go f0 (replicate (length gs) polyZero) polyZero 0
  where
    go p qs remP !steps
      | polyIsZero p = (qs, remP, steps)
      | otherwise =
          let (lmP, lcP) = polyLT p
              indexedGs  = zip [0 :: Int ..] gs
              match      = [ (idx, g, lmG, lcG)
                           | (idx, g) <- indexedGs
                           , not (polyIsZero g)
                           , let (lmG, lcG) = polyLT g
                           , monDivides lmG lmP
                           ]
          in case match of
               ((idx, g, lmG, lcG) : _) ->
                 let qm  = monDiv lmP lmG
                     qc  = lcP / lcG
                     p'  = polySub p (polyMulTerm qm qc g)
                     qs' = [ if i == idx then polyAdd q (polyTerm qc (unMonom qm)) else q
                           | (i, q) <- zip [0 ..] qs ]
                 in go p' qs' remP (steps + 1)
               [] ->
                 let ltP = polyTerm lcP (unMonom lmP)
                 in go (polySub p ltP) qs (polyAdd remP ltP) steps

-- | Algebraic effect signature for degree-bounded polynomial core Poly_{<=d}(Q).
data GrobnerOp r where
  OpSPoly  :: Poly -> Poly -> GrobnerOp Poly
  OpReduce :: Poly -> [Poly] -> GrobnerOp ([Poly], Poly)

-- | Hermann's classical doubly-exponential bound 2*(2d)^(2^(n-1)) for n=3.
hermannBound3 :: Int -> Int
hermannBound3 d = 2 * ((2 * max 1 d) ^ (4 :: Int))

grobnerHandlers :: HandlerTriple GrobnerOp
grobnerHandlers = HandlerTriple
  { hPure = \case
      OpSPoly f g   -> pure (sPoly f g)
      OpReduce f gs -> let (qs, r, _) = polyDivMod f gs in pure (qs, r)
  , hCost = \case
      OpSPoly f g ->
        let sp = sPoly f g
        in CostM (sp, UniversalCost 1 1 (polyDeg sp))
      OpReduce f gs ->
        let (qs, r, st) = polyDivMod f gs
        in CostM ((qs, r), UniversalCost (max 1 st) 1 (max (polyDeg f) (polyDeg r)))
  , hBracket = \case
      OpSPoly f g ->
        let sp = sPoly f g
            d  = max (polyDeg f) (polyDeg g)
        in BracketM (sp, UniversalBracket 1 1 0 (2 * d))
      OpReduce f gs ->
        let (qs, r, st) = polyDivMod f gs
            dMax = maximum (polyDeg f : map polyDeg gs)
            hiSt = max (st + 1) (hermannBound3 dMax)
        in BracketM ((qs, r), UniversalBracket 1 hiSt 0 (hermannBound3 dMax))
  }

-- | Buchberger's algorithm written purely as an agnostic `FreeEff GrobnerOp` program!
--   Returns (reduced Grobner basis, initial max degree, max S-poly degree seen).
buchbergerEff :: [Poly] -> FreeEff GrobnerOp ([Poly], Int, Int)
buchbergerEff gens0 = do
  let g0    = map polyMonic (filter (not . polyIsZero) gens0)
      initD = maximum (0 : map polyDeg g0)
      pairs = [ (i, j) | i <- [0 .. length g0 - 1], j <- [i + 1 .. length g0 - 1] ]
  (basis, maxSDeg) <- loop g0 pairs initD
  redBasis <- interReduce basis
  pure (redBasis, initD, maxSDeg)
  where
    loop gs [] !maxD = pure (gs, maxD)
    loop gs ((i, j):ps) !maxD = do
      sp <- EffCall (OpSPoly (gs !! i) (gs !! j)) EffPure
      let maxD' = max maxD (polyDeg sp)
      (_, remP) <- EffCall (OpReduce sp gs) EffPure
      if polyIsZero remP
        then loop gs ps maxD'
        else do
          let gNew  = polyMonic remP
              k     = length gs
              gs'   = gs ++ [gNew]
              newPs = [ (t, k) | t <- [0 .. k - 1] ]
          loop gs' (ps ++ newPs) (max maxD' (polyDeg gNew))

    -- Minimal + reduced Grobner basis
    interReduce gs = do
      let minimal =
            [ g
            | (i, g) <- zip [0 :: Int ..] gs
            , let (lmG, _) = polyLT g
            , not $ or [ monDivides (fst (polyLT h)) lmG
                       | (j, h) <- zip [0 :: Int ..] gs, j /= i ]
            ]
      reduceEach minimal []

    reduceEach [] acc = pure (reverse acc)
    reduceEach (g:gs) acc = do
      (_, r) <- EffCall (OpReduce g (acc ++ gs)) EffPure
      reduceEach gs (polyMonic r : acc)

-- | Verify Buchberger criterion: all S-polynomials of `gb` reduce to 0.
verifyGrobner :: [Poly] -> Bool
verifyGrobner gb =
  and [ let (_, r, _) = polyDivMod (sPoly (gb !! i) (gb !! j)) gb
        in polyIsZero r
      | i <- [0 .. length gb - 1]
      , j <- [i + 1 .. length gb - 1]
      ]

-- | Certify ideal membership f in <gb> via exact cofactor identity f == sum q_i g_i.
certifyMembership :: Poly -> [Poly] -> (Bool, [Poly])
certifyMembership f gb =
  let (qs, r, _) = polyDivMod f gb
      rebuilt    = foldl polyAdd polyZero (zipWith polyMul qs gb)
  in (polyIsZero r && rebuilt == f, qs)

runInstanceE :: IO Bool
runInstanceE = do
  putStrLn "======================================================================"
  putStrLn "INSTANCE E: Commutative Algebra & Quantitative Grobner Bases (Q[x,y,z])"
  putStrLn "======================================================================"

  let x  = polyTerm 1 [1, 0, 0]
      y  = polyTerm 1 [0, 1, 0]
      z  = polyTerm 1 [0, 0, 1]
      p1 = polyConst 1

  -- E1: Twisted cubic I = <y - x^2, z - x^3>
  let tcGens = [ polySub y (polyMul x x)
               , polySub z (polyMul x (polyMul x x)) ]
      ((tcGB, tcInitD, tcMaxD), tcCost, tcBrk, tcOk) =
        runWithAllHandlers grobnerHandlers (buchbergerEff tcGens)
      tcProbeIn  = polySub (polyTerm 1 [5, 0, 0]) (polyMul y z) -- x^5 - y*z in I (t^5 - t^5 = 0)
      tcProbeOut = polySub (polyTerm 1 [4, 0, 0]) (polyMul y z) -- x^4 - y*z NOT in I (t^4 - t^5 /= 0)
      (tcMemIn, _)  = certifyMembership tcProbeIn tcGB
      (tcMemOut, _) = certifyMembership tcProbeOut tcGB
      tcMem   = tcMemIn && not tcMemOut
      tcValid = verifyGrobner tcGB

  printf "  [E1] Twisted cubic I = <y - x^2, z - x^3> in Q[x,y,z] (grevlex):\n"
  printf "       Initial max deg=%d | Observed S-poly beta=%d << Hermann bound=%d\n"
         tcInitD tcMaxD (hermannBound3 tcInitD)
  printf "       Reduced Grobner basis (%d elems): { %s }\n"
         (length tcGB) (intercalate ",  " (map showPoly tcGB))
  printf "       Buchberger check=%s | Certified x^5-yz in I=%s & x^4-yz not in I=%s\n"
         (show tcValid) (show tcMemIn) (show (not tcMemOut))
  printf "       Handlers: steps=%d, coreCalls=%d, bracket=[%d,%d], ok=%s\n\n"
         (ucSteps tcCost) (ucCoreCalls tcCost) (ubLoSteps tcBrk) (ubHiSteps tcBrk) (show tcOk)

  -- E2: Cyclic-3 I = <x+y+z, xy+yz+zx, xyz-1> (genuine degree jump 3 -> 4!)
  let c3Gens = [ polyAdd x (polyAdd y z)
               , polyAdd (polyMul x y) (polyAdd (polyMul y z) (polyMul z x))
               , polySub (polyMul x (polyMul y z)) p1 ]
      ((c3GB, c3InitD, c3MaxD), c3Cost, c3Brk, c3Ok) =
        runWithAllHandlers grobnerHandlers (buchbergerEff c3Gens)
      c3Valid = verifyGrobner c3GB
      -- Check z^3 - 1 in Cyclic-3!
      (c3Mem, _) = certifyMembership (polySub (polyTerm 1 [0, 0, 3]) p1) c3GB

  printf "  [E2] Cyclic-3 I = <x+y+z, xy+yz+zx, xyz-1> in Q[x,y,z] (grevlex):\n"
  printf "       Initial max deg=%d | S-poly degree jump beta=%d << Hermann bound=%d\n"
         c3InitD c3MaxD (hermannBound3 c3InitD)
  printf "       Reduced Grobner basis (%d elems): { %s }\n"
         (length c3GB) (intercalate ",  " (map showPoly c3GB))
  printf "       Buchberger check=%s | Certified z^3 - 1 in I=%s\n" (show c3Valid) (show c3Mem)
  printf "       Handlers: steps=%d, coreCalls=%d, bracket=[%d,%d], ok=%s\n\n"
         (ucSteps c3Cost) (ucCoreCalls c3Cost) (ubLoSteps c3Brk) (ubHiSteps c3Brk) (show c3Ok)

  -- E3: Hilbert Nullstellensatz certificate (1 in I)
  let nsGens = [ polySub (polyMul x x) y
               , polySub (polyMul x (polyMul x x)) z
               , polyAdd (polySub (polyMul y y) (polyMul x z)) p1 ]
      ((nsGB, nsInitD, nsMaxD), nsCost, nsBrk, nsOk) =
        runWithAllHandlers grobnerHandlers (buchbergerEff nsGens)
      nsUnit = nsGB == [p1]
      -- Explicit cofactor witness: (y + x^2)*(x^2 - y) - x*(x^3 - z) + (y^2 - xz + 1) = 1?
      -- Wait: -(y + x^2)*(x^2 - y) + x*(x^3 - z) + (y^2 - xz + 1) = -x^4 + y^2 + x^4 - xz + y^2 - xz + 1 (not 1)
      -- Exact identity: (x^2 + y)*(x^2 - y) - x*(x^3 - z) + (y^2 - xz + 1) = x^4 - y^2 - x^4 + xz + y^2 - xz + 1 = 1!
      q1 = polyAdd (polyMul x x) y
      q2 = polyScale (-1) x
      q3 = p1
      nsCofactorOk =
        polyAdd (polyMul q1 (nsGens !! 0))
          (polyAdd (polyMul q2 (nsGens !! 1)) (polyMul q3 (nsGens !! 2))) == p1

  printf "  [E3] Hilbert Nullstellensatz I = <x^2 - y, x^3 - z, y^2 - xz + 1>:\n"
  printf "       Initial max deg=%d | Max S-poly deg=%d | Reduced GB = { %s }\n"
         nsInitD nsMaxD (intercalate ", " (map showPoly nsGB))
  printf "       GB == {1}: %s | Exact cofactor identity sum q_i f_i == 1: %s\n"
         (show nsUnit) (show nsCofactorOk)
  printf "       Handlers: steps=%d, coreCalls=%d, bracket=[%d,%d], ok=%s\n\n"
         (ucSteps nsCost) (ucCoreCalls nsCost) (ubLoSteps nsBrk) (ubHiSteps nsBrk) (show nsOk)

  pure (tcValid && tcMem && tcOk && c3Valid && c3Mem && c3Ok && nsUnit && nsCofactorOk && nsOk)

-- ===========================================================================
-- Unified entry point
-- ===========================================================================

runUniversalInstances :: IO ()
runUniversalInstances = do
  t0 <- getMonotonicTime
  putStrLn "======================================================================"
  putStrLn "UNIVERSAL QUANTITATIVE COMPUTABLE CORES: 4 NON-ABELIAN PROTOTYPES"
  putStrLn "Same agnostic Layers I-III (UniversalCore + FreeEff + 3 Handlers)"
  putStrLn "======================================================================"
  putStrLn ""
  okB <- runInstanceB
  okC <- runInstanceC
  okD <- runInstanceD
  okE <- runInstanceE
  t1 <- getMonotonicTime
  printf "======================================================================\n"
  printf "SUMMARY (%.4fs): B(Groups/Dehn)=%s | C(Konig/Automata)=%s | D(Metric)=%s | E(Grobner)=%s\n"
         (t1 - t0) (show okB) (show okC) (show okD) (show okE)
  printf "======================================================================\n"
  if okB && okC && okD && okE
    then putStrLn "[ALL 4 NON-ABELIAN INSTANCES VERIFIED ACROSS PURE / COST / BRACKET HANDLERS]"
    else error "One or more non-abelian universal instances failed verification!"
