{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

module SSM.Cartan
  ( cartanBarComplex
  , cartanReport
  , verifyCartanBarMatchesWbar
  ) where

import Data.Map.Strict qualified as M
import Data.Proxy (Proxy (..))
import GHC.TypeLits (SomeNat (..), someNatVal)
import SSM.Chain
import SSM.EMSpaces
import SSM.SNF
import Text.Printf (printf)

-- | Exact closed-form algebraic Cartan bar complex B-bar(Lambda(a_1) (x) Gamma(a_2))
--   for K(Z/m, 2) using the divided-power Pontryagin product (zero simplices!).
binom :: Int -> Int -> Int
binom n k
  | k < 0 || k > n   = 0
  | k == 0 || k == n = 1
  | otherwise = fromInteger (product [fromIntegral (n - i) | i <- [0 .. k - 1]] `div` product [1 .. fromIntegral k])

cartanBarComplex :: Coeff r => Int -> ChainComplex r
cartanBarComplex m = mkChainComplex ("CartanBar(Z/" ++ show m ++ ",2)") diffFn (Just basisFn)
  where
    basisFn 0   = [GBarGen []]
    basisFn deg = map GBarGen (rec deg)
      where
        rec 0    = [[]]
        rec remD =
          [ (dElem, GEm dElem) : rest
          | dElem <- [1 .. remD - 1]
          , rest  <- rec (remD - dElem - 1)
          ]

    diffFn _ (GBarGen bar) =
      let dInt = fst $ foldl'
            (\(acc, eps) (idx, (di, _)) ->
               let sgn = if even eps then (-1) else 1
                   acc' = if di >= 2 && even di
                          then
                            let nb = take idx bar ++ (di - 1, GEm (di - 1)) : drop (idx + 1) bar
                            in combAddScaled acc (fromIntC (sgn * m)) (M.singleton (GBarGen nb) 1)
                          else acc
               in (acc', eps + di + 1))
            (M.empty, 0 :: Int)
            (zip [0..] bar)
          dExt = fst $ foldl'
            (\(acc, eps) (idx, ((d1, _), (d2, _))) ->
               let eps' = eps + d1 + 1
                   sgn  = if odd eps' then (-1) else 1
                   acc' = if odd d1 && odd d2
                          then acc
                          else
                            let j = d1 `div` 2; k = d2 `div` 2
                                coeff = binom (j + k) j
                                nb = take idx bar ++ (d1 + d2, GEm (d1 + d2)) : drop (idx + 2) bar
                            in combAddScaled acc (fromIntC (sgn * coeff)) (M.singleton (GBarGen nb) 1)
               in (acc', eps'))
            (dInt, 0 :: Int)
            (zip [0..] (zip bar (drop 1 bar)))
      in dExt
    diffFn _ g = error ("cartanBarComplex.diff: " ++ show g)

-- | Check whether closed-form cartanBarComplex m matches the simplicial wbarDirectBplReduction
--   differential on K(Z/m, 2) up to maxDeg (and print any sign discrepancy!).
verifyCartanBarMatchesWbar :: Int -> Int -> IO ()
verifyCartanBarMatchesWbar m maxDeg = do
  let oracle    = mkEMOracle @Int False
      (_, rRaw) = emRaw oracle m 2
      cb        = cartanBarComplex @Int m
      diffs =
        [ (q, g, dSimp, dAlg)
        | q <- [1 .. maxDeg]
        , g <- basisOf cb q
        , let dSimp = cxDiff (redBot rRaw) q g
        , let dAlg  = cxDiff cb q g
        , dSimp /= dAlg
        ]
  if null diffs
    then printf "  [OK] CartanBar(Z/%d, 2) == W-bar BPL EXACTEMENT sur deg 1..%d !\n" m maxDeg
    else do
      printf "  [DIFF] CartanBar(Z/%d, 2) differe de W-bar BPL sur %d generateurs (1ers exemples) :\n" m (length diffs)
      mapM_ (\(q, g, ds, da) -> printf "    deg %d %s : simp=%s vs alg=%s\n" q (show g) (show ds) (show da)) (take 5 diffs)

-- | Compare the effective dimensions of raw W-bar^n vs integral Morse vs
--   FULL recursive Z_(p) Cartan-Morse (now live inside SSM's Whitehead tower!).
cartanReport :: Int -> Int -> Int -> Int -> IO ()
cartanReport p modulus n maxDeg = case someNatVal (fromIntegral p) of
  Nothing -> error ("cartanReport: invalid prime " ++ show p)
  Just (SomeNat (_ :: Proxy p)) -> do
    let label = if modulus == 0
                then "K(Z," ++ show n ++ ")"
                else "K(Z/" ++ show modulus ++ "," ++ show n ++ ")"
        oInt  = mkEMOracle @Int True
        oLoc  = mkEMOracle @(ZLoc p) True
        (_, rRaw)  = emRaw oInt modulus n
        (_, rInt)  = emCompressed oInt modulus n maxDeg
        (_, rLoc)  = emCompressed oLoc modulus n maxDeg
        rawDims  = [ length (basisOf (redBot rRaw) q) | q <- [0 .. maxDeg] ]
        intDims  = [ length (basisOf (redBot rInt) q) | q <- [0 .. maxDeg] ]
        locDims  = [ length (basisOf (redBot rLoc) q) | q <- [0 .. maxDeg] ]
        homs     = [ (q, showHomology (fst (homologyOf (redBot rLoc) q))) | q <- [0 .. maxDeg - 1] ]
    printf "=== Compression recursive Z_(%d) : %s (deg 0..%d) ===\n" p label maxDeg
    printf "  W-bar brut               : %s (total = %d)\n" (show rawDims) (sum rawDims)
    printf "  Morse entier (Z)         : %s (total = %d)\n" (show intDims) (sum intDims)
    printf "  Morse recursif sur Z_(%d): %s (total = %d)\n" p (show locDims) (sum locDims)
    printf "  H_*_(%d) (deg 0..%d)     : %s\n\n" p (maxDeg - 1)
      (unwords [ "H_" ++ show q ++ "=" ++ s | (q, s) <- homs, s /= "0" ])
