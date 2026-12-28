{-# LANGUAGE BangPatterns #-}

-- | C-Motivic Bousfield-Kan Lambda Algebra Lambda^{mot} over F_2[tau]
--   (Isaksen-Wang-Xu / Gheorghe-Wang-Xu / Palmieri), its Unstable Filtration
--   Lambda^{mot}(n), its Cofiber of tau C(tau) =~ E_2^{alg-ANSS}, and its
--   tau-Bockstein Exact Couple!
--
--   Mathematical structure:
--     * Generators: lambda_i (i >= 0) with filtration s = 1, stem k = i,
--       and motivic weight w(lambda_i) = floor((i + 1) / 2).
--     * Central element tau with s = 0, stem = 0, and motivic weight w(tau) = -1.
--     * Motivic Adem relation for j = 2i + 1 + m > 2i:
--         lambda_i * lambda_{2i + 1 + m}
--           = sum_{k >= 0} binom(m - 1 - k, k) * tau^delta * lambda_{i+m-k} * lambda_{2i+1+k}
--       where delta = w(lambda_{i+m-k}) + w(lambda_{2i+1+k}) - w(lambda_i) - w(lambda_{2i+1+m}) in {0, 1}.
--     * Differential (strictly weight-homogeneous by Lucas's theorem, 0 tau factor!):
--         d(lambda_m) = sum_{k >= 1} binom(m - k, k) * lambda_{m - k} * lambda_{k - 1}.
--     * Weight stabilization theorem: since monoWeight m >= 0 for every admissible monomial,
--       multiplication by tau : (Lambda^{mot})^{s, k, w} -> (Lambda^{mot})^{s, k, w-1}
--       is an ISOMORPHISM of chain complexes for all w <= 0! Thus weight w = 0 computes the
--       exact classical limit Ext_A(F_2, F_2), and every tau-torsion drop occurs at w >= 1.
--     * One-pass filtration-preserving reduction in C(tau) = Lambda^{mot}/(tau) gives
--       simultaneously the stable algebraic Adams-Novikov page E_2^{ANSS} AND the
--       unstable motivic C(tau) pages + Curtis EHP persistence bars for ALL spheres S^n!
module SSM.MotivicLambda
  ( MTerm (..)
  , MVec
  , genWeight
  , monoWeight
  , reduceMotivic
  , diffMotivic
  , verifyMotivicAxioms
  , motivicCtauDim
  , motivicExtDim
  , motivicReport
  ) where

import Data.Bits
import Data.IntMap.Strict qualified as IM
import Data.List (intercalate)
import Data.Map.Strict qualified as M
import Data.Set (Set)
import Data.Set qualified as S
import SSM.LambdaAlgebra (Mono, admissibleBasis, binomMod2, f2Rank, reduceFilteredCols)
import Text.Printf (printf)

-- | Motivic weight of a single generator lambda_i: floor((i + 1) / 2).
{-# INLINE genWeight #-}
genWeight :: Int -> Int
genWeight i = (i + 1) `div` 2

-- | Total motivic weight of a monomial lambda_{i_1} ... lambda_{i_s}.
{-# INLINE monoWeight #-}
monoWeight :: Mono -> Int
monoWeight = foldl' (\acc i -> acc + genWeight i) 0

-- | A term tau^e * mono in Lambda^{mot} over F_2[tau] (e >= 0).
--   Its total motivic weight is monoWeight mono - e.
data MTerm = MTerm !Int !Mono
  deriving (Eq, Ord, Show)

type MVec = Set MTerm

mxorInsert :: MTerm -> MVec -> MVec
mxorInsert t s
  | S.member t s = S.delete t s
  | otherwise    = S.insert t s

mxorUnion :: MVec -> MVec -> MVec
mxorUnion a b = S.foldl' (flip mxorInsert) a b

-- | Motivic Adem relation on a non-admissible pair (i, j) with j > 2*i.
--   Returns (delta_tau, i', j') where delta_tau in {0, 1} preserves motivic weight!
ademPairMot :: Int -> Int -> [(Int, Int, Int)]
ademPairMot i j
  | j <= 2 * i = [(0, i, j)]
  | otherwise  =
      let m  = j - 2 * i - 1
          w0 = genWeight i + genWeight j
      in [ (delta, i', j')
         | k <- [0 .. (m - 1) `div` 2]
         , binomMod2 (m - 1 - k) k
         , let i' = i + m - k
         , let j' = 2 * i + 1 + k
         , let delta = genWeight i' + genWeight j' - w0
         ]

-- | Fast stack-based reduction of tau^e0 * m0 in Lambda^{mot} (or mod tau^{cap+1}).
--   Setting mCap = Just 0 computes directly inside the cofiber of tau (C(tau))!
reduceMotivic :: Maybe Int -> Int -> Mono -> MVec
reduceMotivic mCap e0 m0 =
  case mCap of
    Just cap | e0 > cap -> S.empty
    _ -> go [(e0, [], m0)] S.empty
  where
    go [] !done = done
    go ((!e, revPre, cur) : rest) !done =
      case cur of
        [] -> go rest (mxorInsert (MTerm e (reverse revPre)) done)
        [x] -> go rest (mxorInsert (MTerm e (reverse (x : revPre))) done)
        (a : b : suf)
          | b <= 2 * a -> go ((e, a : revPre, b : suf) : rest) done
          | otherwise  ->
              let pushNew acc (dTau, a', b') =
                    let !e' = e + dTau
                    in case mCap of
                         Just cap | e' > cap -> acc
                         _ -> case revPre of
                                []     -> (e', [], a' : b' : suf) : acc
                                (p:ps) -> (e', ps, p : a' : b' : suf) : acc
                  rest' = foldl' pushNew rest (ademPairMot a b)
              in go rest' done

diffGenMot :: Maybe Int -> Int -> MVec
diffGenMot mCap m =
  foldl'
    (\acc k ->
       if binomMod2 (m - k) k
       then mxorUnion acc (reduceMotivic mCap 0 [m - k, k - 1])
       else acc)
    S.empty
    [1 .. m `div` 2]

-- | Differential d on tau^e * mono in Lambda^{mot} (or mod tau^{cap+1}).
diffMotivic :: Maybe Int -> MTerm -> MVec
diffMotivic mCap (MTerm e mon) =
  let dMon = go mon
  in S.foldl'
       (\acc (MTerm e' m') ->
          let !eTot = e + e'
          in case mCap of
               Just cap | eTot > cap -> acc
               _ -> mxorInsert (MTerm eTot m') acc)
       S.empty dMon
  where
    go [] = S.empty
    go (x:xs) =
      let t1 = S.foldl'
                 (\acc (MTerm e1 m1) -> mxorUnion acc (reduceMotivic mCap e1 (m1 ++ xs)))
                 S.empty (diffGenMot mCap x)
          t2 = S.foldl'
                 (\acc (MTerm e2 m2) -> mxorUnion acc (reduceMotivic mCap e2 (x : m2)))
                 S.empty (go xs)
      in mxorUnion t1 t2

-- | Verify d^2 = 0 and exact motivic weight homogeneity on all admissible monomials <= maxStem.
verifyMotivicAxioms :: Int -> IO Int
verifyMotivicAxioms maxStem = do
  let mons = [ (s, k, m)
             | k <- [0 .. maxStem]
             , s <- [1 .. k + 1]
             , m <- admissibleBasis (k + 1) s k
             ]
      badW =
        [ (m, t)
        | (_, _, m) <- mons
        , let w0 = monoWeight m
        , t@(MTerm e m') <- S.toList (diffMotivic Nothing (MTerm 0 m))
        , monoWeight m' - e /= w0 || e < 0
        ]
      badD2 =
        [ (s, k, m, dd)
        | (s, k, m) <- mons
        , let d1 = diffMotivic Nothing (MTerm 0 m)
        , let dd = S.foldl' (\acc t -> mxorUnion acc (diffMotivic Nothing t)) S.empty d1
        , not (S.null dd)
        ]
  case (badW, badD2) of
    ([], []) -> do
      printf "  [OK] Motivic Lambda^{mot} axioms verified: d^2 = 0 & exact weight homogeneity on %d monomials (stems 0..%d)\n"
        (length mons) maxStem
      pure (length mons)
    ((m, t):_, _) -> error ("Motivic weight violation: " ++ show m ++ " -> " ++ show t)
    (_, (s, k, m, dd):_) -> error ("Motivic d^2 /= 0 at (s=" ++ show s ++ ", stem=" ++ show k ++ ") on " ++ show m ++ ": " ++ show dd)

-- | Basis of Lambda^{mot}(n) in fixed tridegree (s, stem = k, weight = w),
--   ordered by increasing first entry i_1!
motivicBasisTrideg :: Maybe Int -> Int -> Int -> Int -> Int -> [MTerm]
motivicBasisTrideg mCap nBound s k w =
  [ MTerm e m
  | m <- admissibleBasis nBound s k
  , let e = monoWeight m - w
  , e >= 0
  , case mCap of
      Nothing  -> True
      Just cap -> e <= cap
  ]

diffMatrixMot :: Maybe Int -> Int -> Int -> Int -> Int -> [Integer]
diffMatrixMot mCap nBound s k w =
  let src = motivicBasisTrideg mCap nBound s k w
      tgt = motivicBasisTrideg mCap nBound (s + 1) (k - 1) w
      idx = M.fromList (zip tgt [0 :: Int ..])
      colVec t =
        S.foldl'
          (\acc t' -> case M.lookup t' idx of
                        Just r  -> setBit acc r
                        Nothing -> error ("diffMatrixMot: missing target " ++ show t'))
          (0 :: Integer)
          (diffMotivic mCap t)
  in map colVec src

-- | Exact F_2-dimension of H^{s, k, w}(Lambda^{mot}(n) / (tau)) = C(tau) cohomology.
motivicCtauDim :: Int -> Int -> Int -> Int -> Int
motivicCtauDim nBound s k w =
  let dimCurr = length (motivicBasisTrideg (Just 0) nBound s k w)
      rkOut   = if k == 0 then 0 else f2Rank (diffMatrixMot (Just 0) nBound s k w)
      rkIn    = if s == 0 then 0 else f2Rank (diffMatrixMot (Just 0) nBound (s - 1) (k + 1) w)
  in dimCurr - rkOut - rkIn

-- | Exact F_2-dimension of motivic Ext^{s, k, w}(Lambda^{mot}(n)) over F_2[tau].
motivicExtDim :: Int -> Int -> Int -> Int -> Int
motivicExtDim nBound s k w =
  let dimCurr = length (motivicBasisTrideg Nothing nBound s k w)
      rkOut   = if k == 0 then 0 else f2Rank (diffMatrixMot Nothing nBound s k w)
      rkIn    = if s == 0 then 0 else f2Rank (diffMatrixMot Nothing nBound (s - 1) (k + 1) w)
  in dimCurr - rkOut - rkIn

termFirstSphere :: MTerm -> Int
termFirstSphere (MTerm _ [])    = 1
termFirstSphere (MTerm _ (i:_)) = i + 1

-- | One-pass filtration-preserving reduction on C(tau) = Lambda^{mot}/(tau) across all (s, k, w).
--   Returns exact C(tau) dimensions for ANY sphere S^n (and stable S^0) plus count of
--   non-trivial unstable motivic EHP differentials in C(tau)!
computeCtauAllSpheres
  :: Int -> Int
  -> (Int -> Int -> Int -> Int -> Int, M.Map (Int, Int) Int)
computeCtauAllSpheres maxStem maxS = (dimAt, ehpCountByStemW)
  where
    nMax = maxStem + 3
    maxWFor k = k + 1

    basisMap :: M.Map (Int, Int, Int) [MTerm]
    basisMap = M.fromList
      [ ((s, k, w), bas)
      | k <- [0 .. maxStem + 1]
      , s <- [0 .. maxS + 1]
      , w <- [0 .. maxWFor k]
      , let bas = motivicBasisTrideg (Just 0) nMax s k w
      , not (null bas)
      ]

    getBas s k w = M.findWithDefault [] (s, k, w) basisMap

    -- For each (s, k, w), store reduced pivot pairs [(srcSphere, tgtSphere)]
    pivotsMap :: M.Map (Int, Int, Int) [(Int, Int)]
    pivotsMap = M.fromList
      [ ((s, k, w), spPairs)
      | k <- [1 .. maxStem + 1]
      , s <- [0 .. maxS]
      , w <- [0 .. maxWFor k]
      , let src = getBas s k w
            tgt = getBas (s + 1) (k - 1) w
      , not (null src) && not (null tgt)
      , let srcSp = IM.fromList (zip [0..] (map termFirstSphere src))
            tgtSp = IM.fromList (zip [0..] (map termFirstSphere tgt))
            tgtIdx = M.fromList (zip tgt [0 :: Int ..])
            colVec t =
              S.foldl'
                (\acc t' -> case M.lookup t' tgtIdx of
                              Just r  -> setBit acc r
                              Nothing -> error ("computeCtauAllSpheres: missing " ++ show t'))
                (0 :: Integer)
                (diffMotivic (Just 0) t)
            raw = reduceFilteredCols (map colVec src)
            spPairs = [ (srcSp IM.! c, tgtSp IM.! r) | (c, r) <- raw ]
      ]

    getPivs s k w = M.findWithDefault [] (s, k, w) pivotsMap

    dimAt n s k w =
      let bas    = getBas s k w
          dCurr  = length [ () | t <- bas, termFirstSphere t <= n ]
          rkOut  = length [ () | (spS, _) <- getPivs s k w, spS <= n ]
          rkIn   = length [ () | (spS, _) <- getPivs (s - 1) (k + 1) w, spS <= n ]
      in dCurr - rkOut - rkIn

    -- Count non-trivial motivic EHP differentials targeting stem k, weight w (srcSphere > tgtSphere)
    ehpCountByStemW = M.fromListWith (+)
      [ ((k, w), 1)
      | k <- [1 .. maxStem]
      , s <- [1 .. maxS]
      , w <- [0 .. maxWFor k]
      , (spSrc, spTgt) <- getPivs (s - 1) (k + 1) w
      , spSrc > spTgt
      ]

-- | One-pass stable C-motivic Ext_{A^{mot}} over F_2[tau] (computing each matrix ONCE!).
computeStableMotivicExt :: Int -> Int -> (Int -> Int -> Int -> Int)
computeStableMotivicExt maxStem maxS = dimAt
  where
    nMax = maxStem + 3
    maxWFor k = k + 1

    -- Precompute rk(d : (s, k, w) -> (s+1, k-1, w)) ONCE for each (s, k, w) with w >= 0
    rankMap :: M.Map (Int, Int, Int) Int
    rankMap = M.fromList
      [ ((s, k, w), f2Rank (diffMatrixMot Nothing nMax s k w))
      | k <- [1 .. maxStem + 1]
      , s <- [0 .. maxS]
      , w <- [0 .. maxWFor k]
      ]

    -- Precompute basis sizes
    sizeMap :: M.Map (Int, Int, Int) Int
    sizeMap = M.fromList
      [ ((s, k, w), length (motivicBasisTrideg Nothing nMax s k w))
      | k <- [0 .. maxStem + 1]
      , s <- [0 .. maxS + 1]
      , w <- [0 .. maxWFor k]
      ]

    -- By the weight stabilization theorem, w < 0 is canonically isomorphic to w = 0!
    dimAt s k w0 =
      let w = max 0 w0
          dCurr = M.findWithDefault 0 (s, k, w) sizeMap
          rkOut = if k == 0 then 0 else M.findWithDefault 0 (s, k, w) rankMap
          rkIn  = if s == 0 then 0 else M.findWithDefault 0 (s - 1, k + 1, w) rankMap
      in dCurr - rkOut - rkIn

-- | Print comparative report:
--   (1) C(tau) = Algebraic Adams-Novikov E_2-page (chromatic BP_*BP) up to maxStem,
--   (2) Full C-motivic Adams E_2-page over F_2[tau] (tau-free vs tau-torsion drops),
--   (3) Unstable Motivic C(tau) for S^2, S^3, S^4, S^5 (with EHP differential counts in C(tau))!
motivicReport :: Int -> Int -> IO ()
motivicReport maxStem maxS = do
  _ <- verifyMotivicAxioms (min 14 maxStem)
  let nStab = maxStem + 3
      (ctauDim, ehpCtau) = computeCtauAllSpheres maxStem maxS
      motDim = computeStableMotivicExt maxStem maxS

  -- Cross-check weight stabilization theorem (w = 0 == w = -1) on stems 0..6
  let stabBad =
        [ (s, k)
        | k <- [0 .. min 6 maxStem]
        , s <- [0 .. min 6 maxS]
        , motivicExtDim nStab s k 0 /= motivicExtDim nStab s k (-1)
        ]
  case stabBad of
    [] -> printf "  [OK] Weight stabilization verified: Ext^{s,k,0} =~ Ext^{s,k,-1} (= classical Ext_A)\n"
    (e:_) -> error ("Weight stabilization mismatch at " ++ show e)

  printf "\n=== 1. Cofiber of tau : H^{s,k,w}(Lambda^{mot}/(tau)) =~ E_2^{ANSS} [stable, stems 0..%d, s <= %d] ===\n"
    maxStem maxS
  mapM_ (\k -> do
    let maxW = k + 1
        entries =
          [ (s, w, d)
          | s <- [0 .. maxS]
          , w <- [0 .. maxW]
          , let d = ctauDim nStab s k w
          , d > 0
          ]
        str = if null entries
              then "0"
              else intercalate ", " [ "(s=" ++ show s ++ ",w=" ++ show w ++ "):" ++ show d | (s, w, d) <- entries ]
    printf "  stem %2d : %s\n" k str
    ) [0 .. maxStem]

  printf "\n=== 2. C-Motivic Adams E_2^{s,k,w}(S^{0,0}) over F_2[tau] [tau-free vs tau-torsion, stems 0..%d] ===\n" maxStem
  mapM_ (\k -> do
    let maxW = k + 1
        rows =
          [ (s, w, d, dPrev)
          | s <- [0 .. maxS]
          , w <- [1 .. maxW]
          , let d = motDim s k w
          , let dPrev = motDim s k (w - 1)
          , d > dPrev
          ]
        stabEntries = [ "s=" ++ show s ++ ":" ++ show dc | s <- [0 .. maxS], let dc = motDim s k 0, dc > 0 ]
        torsNotes =
          [ "s=" ++ show s ++ ",w=" ++ show w ++ "(+" ++ show (d - dPrev) ++ " tor)"
          | (s, w, d, dPrev) <- rows
          ]
    printf "  stem %2d | classic(w<=0): %-32s | tau-torsion: %s\n"
      k
      (if null stabEntries then "0" else intercalate "," stabEntries)
      (if null torsNotes then "-" else intercalate "; " torsNotes)
    ) [0 .. maxStem]

  let uStem = min 14 maxStem
  printf "\n=== 3. Unstable Motivic C(tau) for S^2, S^3, S^4, S^5 [stems 0..%d, s <= %d] ===\n" uStem maxS
  mapM_ (\n -> do
    printf "  -- S^%d : H^{s,k,w}(Lambda^{mot}(%d)/(tau)) --\n" n n
    mapM_ (\k -> do
      let entries =
            [ (s, w, d)
            | s <- [0 .. maxS]
            , w <- [0 .. k + 1]
            , let d = ctauDim n s k w
            , d > 0
            ]
          str = if null entries
                then "0"
                else intercalate ", " [ "(s=" ++ show s ++ ",w=" ++ show w ++ "):" ++ show d | (s, w, d) <- entries ]
      printf "    stem %2d : %s\n" k str
      ) [0 .. uStem]
    ) [2, 3, 4, 5]

  printf "\n=== 4. Motivic EHP Differentials Surviving in C(tau) = Lambda^{mot}/(tau) [stems 1..%d] ===\n" maxStem
  mapM_ (\k -> do
    let entries = [ (w, c) | w <- [0 .. k + 1], let c = M.findWithDefault 0 (k, w) ehpCtau, c > 0 ]
        tot = sum (map snd entries)
        str = if null entries then "0" else intercalate ", " [ "w=" ++ show w ++ ":" ++ show c | (w, c) <- entries ]
    printf "  stem %2d (total=%3d) : %s\n" k tot str
    ) [1 .. maxStem]
