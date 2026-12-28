{-# LANGUAGE BangPatterns #-}

-- | Mod-2 Bousfield-Kan Lambda algebra, Unstable Adams Spectral Sequence (UASS)
--   E_2-pages H^{s,t}(Lambda(n)) for all spheres S^n, and the Exact Algebraic
--   EHP Spectral Sequence / Curtis Table (Bousfield-Curtis-Kan-Quillen-Rector-Schlesinger 1966).
--
--   Conventions (mod 2):
--     * Generators: lambda_i (i >= 0) of filtration s = 1, stem t - s = i.
--     * Admissible basis of Lambda(n): (i_1, ..., i_s) with i_1 < n and 2*i_r >= i_{r+1}.
--     * Adem relation for j > 2*i (m = j - 2*i - 1 >= 0):
--         lambda_i * lambda_{2i + 1 + m}
--           = sum_{k >= 0} binom(m - 1 - k, k) * lambda_{i + m - k} * lambda_{2i + 1 + k}  (mod 2)
--       (equals 0 when m = 0).
--     * Differential (derivation mod 2, s -> s + 1, stem -> stem - 1):
--         d(lambda_m) = sum_{k >= 1} binom(m - k, k) * lambda_{m - k} * lambda_{k - 1}  (mod 2).
--     * Filtration-preserving column reduction (Curtis / Barannikov persistence algorithm)
--       on the admissible basis ordered by increasing first entry i_1 simultaneously yields:
--         (1) UASS E_2^{s, n+k}(S^n) = H^{s, k}(Lambda(n)) for ALL spheres S^n in one pass,
--         (2) Exact EHP differentials d_r^{EHP}(m_src @ S^{i_1+1}) = m_tgt @ S^{j_1+1} (i_1 > j_1),
--         (3) Permanent stable cycles (Ext_A^{s,t}(F_2, F_2)) with their sphere of origin S^{j_1+1}.
module SSM.LambdaAlgebra
  ( Mono
  , LVec
  , EhpDiff (..)
  , PermanentCycle (..)
  , binomMod2
  , highestBit
  , reduceMono
  , mulLambda
  , diffLambda
  , admissibleBasis
  , verifyLambdaAxioms
  , f2Rank
  , reduceFilteredCols
  , uassE2Dim
  , uassTable
  , curtisExactReport
  ) where

import Data.Bits
import Data.IntMap.Strict (IntMap)
import Data.IntMap.Strict qualified as IM
import Data.List (intercalate, sortOn)
import Data.Map.Strict qualified as M
import Data.Set (Set)
import Data.Set qualified as S
import Data.Word (Word64)
import Text.Printf (printf)

-- | A monomial lambda_{i_1} ... lambda_{i_s} represented as [i_1, ..., i_s].
type Mono = [Int]

-- | Sparse vector over F_2 = symmetric difference of monomial sets.
type LVec = Set Mono

xorInsert :: Mono -> LVec -> LVec
xorInsert m s
  | S.member m s = S.delete m s
  | otherwise    = S.insert m s

xorUnion :: LVec -> LVec -> LVec
xorUnion a b = S.foldl' (flip xorInsert) a b

-- | Lucas's theorem: binom(n, k) mod 2 == 1 iff (k .&. n) == k (for 0 <= k <= n).
{-# INLINE binomMod2 #-}
binomMod2 :: Int -> Int -> Bool
binomMod2 n k
  | k < 0 || k > n = False
  | otherwise      = (k .&. n) == k

-- | Fast highest set bit index for a positive arbitrary-precision Integer (64-bit chunks).
{-# INLINE highestBit #-}
highestBit :: Integer -> Int
highestBit = go 0
  where
    go !acc !x
      | x <= 0xffffffffffffffff =
          acc + (63 - countLeadingZeros (fromIntegral x :: Word64))
      | otherwise = go (acc + 64) (shiftR x 64)

-- | One-step Adem relation on a non-admissible pair (i, j) with j > 2*i.
ademPair :: Int -> Int -> [(Int, Int)]
ademPair i j
  | j <= 2 * i = [(i, j)]
  | otherwise  =
      let m = j - 2 * i - 1
      in [ (i + m - k, 2 * i + 1 + k)
         | k <- [0 .. (m - 1) `div` 2]
         , binomMod2 (m - 1 - k) k
         ]

-- | Fast stack-based reduction of an arbitrary monomial to admissible normal form (mod 2).
--   Each Adem rewrite strictly increases the leftmost non-admissible index while preserving stem.
reduceMono :: Mono -> LVec
reduceMono m0 = go [([], m0)] S.empty
  where
    go [] !done = done
    go ((revPre, cur) : rest) !done =
      case cur of
        [] -> go rest (xorInsert (reverse revPre) done)
        [x] -> go rest (xorInsert (reverse (x : revPre)) done)
        (a : b : suf)
          | b <= 2 * a -> go ((a : revPre, b : suf) : rest) done
          | otherwise  ->
              let pushNew acc (a', b') =
                    case revPre of
                      []     -> ([], a' : b' : suf) : acc
                      (p:ps) -> (ps, p : a' : b' : suf) : acc
                  rest' = foldl' pushNew rest (ademPair a b)
              in go rest' done

-- | Product of two admissible monomials in Lambda (reduced to admissible basis).
mulLambda :: Mono -> Mono -> LVec
mulLambda m1 m2 = reduceMono (m1 ++ m2)

-- | Differential of a single generator lambda_m (mod 2, already admissible!).
diffGen :: Int -> LVec
diffGen m =
  foldl'
    (\acc k ->
       if binomMod2 (m - k) k
       then xorUnion acc (reduceMono [m - k, k - 1])
       else acc)
    S.empty
    [1 .. m `div` 2]

-- | Differential d : Lambda^{s, stem} -> Lambda^{s+1, stem-1} (derivation mod 2).
diffLambda :: Mono -> LVec
diffLambda [] = S.empty
diffLambda (x:xs) =
  let t1 = S.foldl' (\acc m -> xorUnion acc (reduceMono (m ++ xs))) S.empty (diffGen x)
      t2 = S.foldl' (\acc m -> xorUnion acc (reduceMono (x : m))) S.empty (diffLambda xs)
  in xorUnion t1 t2

-- | All admissible monomials of filtration s, stem k, and first entry < nBound,
--   generated in strictly increasing order of first entry i_1 (then lexicographically).
admissibleBasis :: Int -> Int -> Int -> [Mono]
admissibleBasis nBound s k
  | s < 0 || k < 0 = []
  | s == 0         = [[] | k == 0]
  | otherwise      = go (nBound - 1) s k
  where
    go _ 0 0 = [[]]
    go _ 0 _ = []
    go maxFirst remS remK
      | maxFirst < 0 || remK < 0 = []
      | otherwise =
          [ i : rest
          | i <- [0 .. min maxFirst remK]
          , rest <- go (2 * i) (remS - 1) (remK - i)
          ]

-- | Verify d^2 = 0 and stability of Lambda(n) under d across all stems <= maxStem.
verifyLambdaAxioms :: Int -> IO Int
verifyLambdaAxioms maxStem = do
  let mons = [ (s, k, m)
             | k <- [0 .. maxStem]
             , s <- [1 .. k + 1]
             , m <- admissibleBasis (k + 1) s k
             ]
      badD2 =
        [ (s, k, m, dd)
        | (s, k, m) <- mons
        , let d1 = diffLambda m
        , let dd = S.foldl' (\acc x -> xorUnion acc (diffLambda x)) S.empty d1
        , not (S.null dd)
        ]
      badSub =
        [ (s, k, m, x)
        | (s, k, m@(i1:_)) <- mons
        , x@(j1:_) <- S.toList (diffLambda m)
        , j1 > i1
        ]
  case (badD2, badSub) of
    ([], []) -> do
      printf "  [OK] Lambda algebra axioms verified: d^2 = 0 & d(Lambda(n)) <= Lambda(n) on %d monomials (stems 0..%d)\n"
        (length mons) maxStem
      pure (length mons)
    ((s, k, m, dd):_, _) ->
      error ("Lambda d^2 /= 0 at (s=" ++ show s ++ ", stem=" ++ show k ++ ") on " ++ show m ++ ": " ++ show dd)
    (_, (s, k, m, x):_) ->
      error ("Lambda(n) not closed under d at (s=" ++ show s ++ ", stem=" ++ show k ++ "): " ++ show m ++ " -> " ++ show x)

-- ---------------------------------------------------------------------------
-- Exact F_2 Gaussian elimination & filtration-preserving Curtis/Barannikov reduction
-- ---------------------------------------------------------------------------

-- | Filtration-preserving left-to-right column reduction over F_2.
--   Given columns ordered by increasing source filtration, eliminates each column
--   using previous pivots (lowest-to-highest column index) targeting the highest
--   set row bit. Returns the list of (colIdx, pivotRowIdx) persistence pairs!
reduceFilteredCols :: [Integer] -> [(Int, Int)]
reduceFilteredCols cols =
  IM.foldlWithKey' (\acc r (cIdx, _) -> (cIdx, r) : acc) [] finalPivs
  where
    finalPivs :: IntMap (Int, Integer)
    finalPivs = snd $ foldl' step (0 :: Int, IM.empty) cols

    step (!cIdx, !pivs) !col = (cIdx + 1, insertCol cIdx pivs col)

    insertCol !cIdx !pivs !vec
      | vec == 0  = pivs
      | otherwise =
          let !r = highestBit vec
          in case IM.lookup r pivs of
               Nothing      -> IM.insert r (cIdx, vec) pivs
               Just (_, pV) -> insertCol cIdx pivs (xor vec pV)

-- | Exact rank over F_2 of a list of bitmask vectors.
f2Rank :: [Integer] -> Int
f2Rank = length . reduceFilteredCols

-- | Differential matrix d : Lambda(n)^{s, k} -> Lambda(n)^{s+1, k-1} as F_2 column bitmasks.
diffMatrixF2 :: Int -> Int -> Int -> [Integer]
diffMatrixF2 nBound s k =
  let src = admissibleBasis nBound s k
      tgt = admissibleBasis nBound (s + 1) (k - 1)
      idx = M.fromList (zip tgt [0 :: Int ..])
      colVec m =
        S.foldl'
          (\acc x -> case M.lookup x idx of
                       Just r  -> setBit acc r
                       Nothing -> error ("diffMatrixF2: target missing " ++ show x))
          (0 :: Integer)
          (diffLambda m)
  in map colVec src

-- | Exact dimension of UASS E_2^{s, n+k}(S^n) = H^{s, k}(Lambda(n)) (single bidegree).
uassE2Dim :: Int -> Int -> Int -> Int
uassE2Dim nBound s k =
  let dimCurr = length (admissibleBasis nBound s k)
      rkOut   = if k == 0 then 0 else f2Rank (diffMatrixF2 nBound s k)
      rkIn    = if s == 0 then 0 else f2Rank (diffMatrixF2 nBound (s - 1) (k + 1))
  in dimCurr - rkOut - rkIn

-- | Print the UASS E_2-page table for a single sphere S^n.
uassTable :: String -> Int -> Int -> Int -> IO [(Int, [(Int, Int)])]
uassTable label nBound maxStem maxS = do
  printf "=== UASS E_2^{s, n+k}(%s) = H^{s, k}(Lambda(%d)) [stems k = 0..%d] ===\n"
    label nBound maxStem
  mapM (\k -> do
    let entries = [ (s, d) | s <- [0 .. maxS], let d = uassE2Dim nBound s k, d > 0 ]
        str = if null entries
              then "0"
              else intercalate ", " [ "s=" ++ show s ++ ":" ++ show d | (s, d) <- entries ]
    printf "  stem %2d : %s\n" k str
    pure (k, entries)) [0 .. maxStem]

-- ---------------------------------------------------------------------------
-- Exact One-Pass Curtis Algorithm & EHP Persistence Bars
-- ---------------------------------------------------------------------------

-- | An explicit EHP differential in the Curtis table:
--   d_r^{EHP}(srcMono @ S^{srcSphere}) = tgtMono @ S^{tgtSphere},
--   where tgtMono (in filtration tgtS, stem tgtK) is born on S^{tgtSphere}
--   and dies on S^{srcSphere} (with srcSphere > tgtSphere).
data EhpDiff = EhpDiff
  { ehpTgtS      :: !Int
  , ehpTgtK      :: !Int
  , ehpTgtMono   :: !Mono
  , ehpTgtSphere :: !Int
  , ehpSrcMono   :: !Mono
  , ehpSrcSphere :: !Int
  } deriving (Eq, Show)

-- | A surviving permanent cycle in Ext_A^{s, s+k}(F_2, F_2) with its sphere of origin.
data PermanentCycle = PermanentCycle
  { pcS      :: !Int
  , pcK      :: !Int
  , pcMono   :: !Mono
  , pcOrigin :: !Int
  } deriving (Eq, Show)

firstSphere :: Mono -> Int
firstSphere []    = 1
firstSphere (i:_) = i + 1

showMono :: Mono -> String
showMono [] = "1"
showMono xs = "[" ++ intercalate "," (map show xs) ++ "]"

-- | Compute the FULL Curtis table (all spheres S^2..S^infty simultaneously!)
--   up to stem maxStem and filtration maxS in ONE pass per bidegree (s, k).
--   Also cross-checks persistence-derived UASS dimensions against direct uassE2Dim
--   on stems 0..6!
curtisExactReport :: Int -> Int -> IO ()
curtisExactReport maxStem maxS = do
  let nMax = maxStem + 3
      -- Basis for each (s, k) with 0 <= k <= maxStem + 1, 0 <= s <= maxS + 1
      basisMap :: M.Map (Int, Int) [Mono]
      basisMap = M.fromList
        [ ((s, k), admissibleBasis nMax s k)
        | k <- [0 .. maxStem + 1]
        , s <- [0 .. maxS + 1]
        ]

      getBasis s k = M.findWithDefault [] (s, k) basisMap

      -- Filtered column reduction of d : Lambda^{s, k} -> Lambda^{s+1, k-1}
      -- Returns [(srcIdx, tgtIdx, srcMono, tgtMono)]
      pivotsMap :: M.Map (Int, Int) [(Int, Int, Mono, Mono)]
      pivotsMap = M.fromList
        [ ((s, k), pairs)
        | k <- [1 .. maxStem + 1]
        , s <- [0 .. maxS]
        , let src = getBasis s k
              tgt = getBasis (s + 1) (k - 1)
              srcArr = IM.fromList (zip [0..] src)
              tgtArr = IM.fromList (zip [0..] tgt)
              tgtIdx = M.fromList (zip tgt [0 :: Int ..])
              colVec m =
                S.foldl'
                  (\acc x -> case M.lookup x tgtIdx of
                               Just r  -> setBit acc r
                               Nothing -> error ("curtisExactReport: target missing " ++ show x))
                  (0 :: Integer)
                  (diffLambda m)
              rawPairs = reduceFilteredCols (map colVec src)
              pairs = [ (c, r, srcArr IM.! c, tgtArr IM.! r) | (c, r) <- rawPairs ]
        ]

      getPivots s k = M.findWithDefault [] (s, k) pivotsMap

      -- Partition basis of (s, k) into permanent cycles & non-trivial EHP bars
      analyzeBideg s k =
        let bas     = getBasis s k
            outPivs = getPivots s k         -- d : (s, k) -> (s+1, k-1)
            inPivs  = getPivots (s - 1) (k + 1) -- d : (s-1, k+1) -> (s, k)
            outCols = S.fromList [ c | (c, _, _, _) <- outPivs ]
            inRows  = IM.fromList [ (r, (mSrc, mTgt)) | (_, r, mSrc, mTgt) <- inPivs ]
            go idx m (perms, diffs)
              | S.member idx outCols = (perms, diffs)
              | otherwise =
                  case IM.lookup idx inRows of
                    Nothing ->
                      (PermanentCycle s k m (firstSphere m) : perms, diffs)
                    Just (mSrc, mTgt) ->
                      let spSrc = firstSphere mSrc
                          spTgt = firstSphere mTgt
                      in if spSrc > spTgt
                         then (perms, EhpDiff s k mTgt spTgt mSrc spSrc : diffs)
                         else (perms, diffs)
            (ps, ds) = foldr (\(idx, m) acc -> go idx m acc) ([], []) (zip [0..] bas)
        in (sortOn pcOrigin ps, sortOn (\d -> (ehpTgtSphere d, ehpSrcSphere d)) ds)

      bidegData :: M.Map (Int, Int) ([PermanentCycle], [EhpDiff])
      bidegData = M.fromList
        [ ((s, k), analyzeBideg s k)
        | k <- [0 .. maxStem]
        , s <- [0 .. maxS]
        ]

      -- Exact UASS E_2^{s, n+k}(S^n) read directly from Curtis persistence bars!
      uassDimFromCurtis n s k =
        let (perms, diffs) = M.findWithDefault ([], []) (s, k) bidegData
            nPerm = length [ () | p <- perms, pcOrigin p <= n ]
            nBar  = length [ () | d <- diffs, ehpTgtSphere d <= n, n < ehpSrcSphere d ]
        in nPerm + nBar

  -- Automatic mathematical cross-check against direct uassE2Dim on stems 0..6, n=2..8
  let mismatches =
        [ (n, s, k, d1, d2)
        | n <- [2 .. 8]
        , k <- [0 .. min 6 maxStem]
        , s <- [0 .. min 6 maxS]
        , let d1 = uassDimFromCurtis n s k
        , let d2 = uassE2Dim n s k
        , d1 /= d2
        ]
  case mismatches of
    [] -> printf "  [OK] Curtis persistence bars verified identical to direct UASS E_2(S^n) on n=2..8, stems 0..%d!\n" (min 6 maxStem)
    (e:_) -> error ("Curtis/UASS mismatch: " ++ show e)

  -- 1. Print UASS E_2 pages for S^2, S^3, S^4, S^5 and stable S^0
  mapM_ (\(lbl, nB) -> do
    printf "\n=== UASS E_2^{s, n+k}(%s) = H^{s, k}(Lambda(%d)) [stems 0..%d, s <= %d] ===\n"
      lbl nB maxStem maxS
    mapM_ (\k -> do
      let entries = [ (s, d) | s <- [0 .. maxS], let d = uassDimFromCurtis nB s k, d > 0 ]
          str = if null entries
                then "0"
                else intercalate ", " [ "s=" ++ show s ++ ":" ++ show d | (s, d) <- entries ]
      printf "  stem %2d : %s\n" k str
      ) [0 .. maxStem]
    ) [("S^2", 2), ("S^3", 3), ("S^4", 4), ("S^5", 5), ("S^0 (stable)", nMax)]

  -- 2. Print Exact Curtis Table (permanent cycles with sphere of origin + explicit EHP differentials)
  printf "\n=== Exact Curtis Table : Permanent Cycles & EHP Differentials (stems 1..%d, s <= %d) ===\n"
    maxStem maxS
  mapM_ (\k -> do
    let allPerms = concat [ fst (M.findWithDefault ([], []) (s, k) bidegData) | s <- [1 .. maxS] ]
        allDiffs = concat [ snd (M.findWithDefault ([], []) (s, k) bidegData) | s <- [1 .. maxS] ]
        pStr = if null allPerms
               then "none"
               else intercalate ", "
                 [ "s=" ++ show (pcS p) ++ ":" ++ showMono (pcMono p) ++ "@S^" ++ show (pcOrigin p)
                 | p <- allPerms ]
        dStr = if null allDiffs
               then "none"
               else intercalate "; "
                 [ "s=" ++ show (ehpTgtS d) ++ ":" ++ showMono (ehpSrcMono d) ++ "@S^" ++ show (ehpSrcSphere d)
                   ++ "->" ++ showMono (ehpTgtMono d) ++ "@S^" ++ show (ehpTgtSphere d)
                 | d <- take 12 allDiffs ]
               ++ (if length allDiffs > 12 then " ... (+" ++ show (length allDiffs - 12) ++ " more)" else "")
    printf "  stem %2d | stable(%2d): %s\n" k (length allPerms) pStr
    printf "          | EHP(%3d)  : %s\n" (length allDiffs) dStr
    ) [1 .. maxStem]
