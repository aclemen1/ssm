{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

module SSM.EMSpaces
  ( AbSimplicialGroup (..)
  , kz1
  , kz1Reduction
  , kzm1
  , kzm1Reduction
  , wbar
  , wbarDirectBplReduction
  , kSimp
  , EMOracle (..)
  , mkEMOracle
  , cpSpace
  , attachMooreToCP
  , changC4
  , rpTruncated
  , cocycleToTwistingOperator
  ) where

import Data.Bits
import Data.Map.Strict qualified as M
import Data.Set qualified as S
import SSM.Chain
import SSM.Simplicial

-- ---------------------------------------------------------------------------
-- 1. Simplicial abelian groups (purely combinatorial)
-- ---------------------------------------------------------------------------

data AbSimplicialGroup = AbSimplicialGroup
  { abSS   :: !SimplicialSet
  , abZero :: !(Int -> AbSm)
  , abAdd  :: !(Int -> AbSm -> AbSm -> AbSm)
  , abNeg  :: !(Int -> AbSm -> AbSm)
  }

-- ---------------------------------------------------------------------------
-- 2. K(Z, 1) and K(Z/m, 1) with explicit Mac Lane / Rubio-Sergeraert reductions
-- ---------------------------------------------------------------------------

normalizeBarTuple :: [Int] -> AbSm
normalizeBarTuple vals =
  let (dgop, nonZeros) = foldl' step (0, []) (zip [0..] vals)
  in AbSm dgop (GBar (reverse nonZeros))
  where
    step (!d, acc) (i, v)
      | v == 0    = (d .|. bit i, acc)
      | otherwise = (d, v : acc)

expandBarAbSm :: Int -> AbSm -> [Int]
expandBarAbSm _   (AbSm 0 (GBar xs)) = xs
expandBarAbSm dim (AbSm m (GBar xs)) = go 0 xs
  where
    go !i remXs
      | i >= dim    = []
      | testBit m i = 0 : go (i + 1) remXs
      | otherwise   = case remXs of
          (y:ys) -> y : go (i + 1) ys
          []     -> error "expandBarAbSm: length mismatch"
expandBarAbSm _ ab = error ("expandBarAbSm: " ++ show ab)

kz1 :: AbSimplicialGroup
kz1 = AbSimplicialGroup ss zeroFn addFn negFn
  where
    ss = mkSimplicialSet "K(Z,1)" faceFn Nothing (GBar [])
    faceFn i dim (GBar xs)
      | i == 0    = normalizeBarTuple (tail xs)
      | i == dim  = normalizeBarTuple (init xs)
      | otherwise =
          let (pre, rest) = splitAt (i - 1) xs
          in case rest of
               (a:b:tl) -> normalizeBarTuple (pre ++ (a + b) : tl)
               _        -> error "kz1.face"
    faceFn _ _ g = error ("kz1.face: " ++ show g)

    zeroFn dim = AbSm (bit dim - 1) (GBar [])
    addFn dim a b = normalizeBarTuple (zipWith (+) (expandBarAbSm dim a) (expandBarAbSm dim b))
    negFn _ (AbSm d (GBar xs)) = AbSm d (GBar (map negate xs))
    negFn _ ab = error ("kz1.neg: " ++ show ab)

kzm1 :: Int -> AbSimplicialGroup
kzm1 m = AbSimplicialGroup ss zeroFn addFn negFn
  where
    ss = mkSimplicialSet ("K(Z/" ++ show m ++ ",1)") faceFn (Just basisFn) (GBar [])
    faceFn i dim (GBar xs)
      | i == 0    = normalizeBarTuple (tail xs)
      | i == dim  = normalizeBarTuple (init xs)
      | otherwise =
          let (pre, rest) = splitAt (i - 1) xs
          in case rest of
               (a:b:tl) -> normalizeBarTuple (pre ++ ((a + b) `mod` m) : tl)
               _        -> error "kzm1.face"
    faceFn _ _ g = error ("kzm1.face: " ++ show g)

    zeroFn dim = AbSm (bit dim - 1) (GBar [])
    addFn dim a b = normalizeBarTuple (zipWith (\x y -> (x + y) `mod` m) (expandBarAbSm dim a) (expandBarAbSm dim b))
    negFn _ (AbSm d (GBar xs)) = AbSm d (GBar (map (\x -> (-x) `mod` m) xs))
    negFn _ ab = error ("kzm1.neg: " ++ show ab)

    basisFn 0 = [GBar []]
    basisFn d = map GBar (sequence (replicate d [1 .. m - 1]))

{-# INLINABLE kz1Reduction #-}
kz1Reduction :: Coeff r => AbSimplicialGroup -> Reduction r
kz1Reduction k = mkReduction (ssChainCx (abSS k)) bot fFn gFn hFn
  where
    bot = mkChainComplex "Lambda(e1)" (\_ _ -> M.empty) (Just basisFn)
    basisFn 0 = [GEm 0]
    basisFn 1 = [GEm 1]
    basisFn _ = []

    fFn 0 _                        = M.singleton (GEm 0) 1
    fFn 1 (GSimplex (GBar (x0:_))) = combSingle (GEm 1) (fromIntC x0)
    fFn _ _                        = M.empty

    gFn 0 _ = M.singleton (GSimplex (GBar [])) 1
    gFn 1 _ = M.singleton (GSimplex (GBar [1])) 1
    gFn _ _ = M.empty

    hFn 0 _ = M.empty
    hFn _ (GSimplex (GBar (k0:rest)))
      | k0 > 1    = foldl' (\acc j -> combAddScaled acc (-1) (M.singleton (GSimplex (GBar (1:j:rest))) 1)) M.empty [1 .. k0 - 1]
      | k0 < 0    = foldl' (\acc j -> combAddScaled acc 1    (M.singleton (GSimplex (GBar (1:(-j - 1):rest))) 1)) M.empty [0 .. (-k0) - 1]
      | otherwise = M.empty
    hFn _ _ = M.empty

{-# INLINABLE kzm1Reduction #-}
kzm1Reduction :: Coeff r => Int -> AbSimplicialGroup -> Reduction r
kzm1Reduction m k = mkReduction (ssChainCx (abSS k)) bot fFn gFn hFn
  where
    bot = mkChainComplex ("Cartan(Z/" ++ show m ++ ",1)") botDiff (Just basisFn)
    botDiff q _
      | q >= 2 && even q = M.singleton (GEm (q - 1)) (fromIntC m)
      | otherwise        = M.empty
    basisFn q
      | q >= 0    = [GEm q]
      | otherwise = []

    allCarries []       = True
    allCarries [_]      = True
    allCarries (a:b:tl) = (a + b >= m) && allCarries tl

    fFn 0 _ = M.singleton (GEm 0) 1
    fFn q (GSimplex (GBar xs))
      | not (allCarries xs) = M.empty
      | odd q               = combSingle (GEm q) (fromIntC (last xs))
      | otherwise           = M.singleton (GEm q) 1
    fFn _ g = error ("kzm1Reduction.f: " ++ show g)

    gFn 0 _ = M.singleton (GSimplex (GBar [])) 1
    gFn q _ =
      let pairs = sequence (replicate (q `div` 2) [1 .. m - 1])
          mk vs = concatMap (\v -> [1, v]) vs ++ [1 | odd q]
      in M.fromList [ (GSimplex (GBar (mk vs)), 1) | vs <- pairs ]

    hFn q _ | q <= 0 = M.empty
    hFn q (GSimplex (GBar xs@(x0:rest))) =
      let t1 = if x0 > 1
               then foldl' (\acc j -> combAddScaled acc (-1) (M.singleton (GSimplex (GBar (1:j:rest))) 1)) M.empty [1 .. x0 - 1]
               else M.empty
      in case xs of
           (a:b:tl) | q >= 3 && a + b >= m ->
             let sub = hFn (q - 2) (GSimplex (GBar tl))
             in if M.null sub
                then t1
                else M.foldlWithKey'
                       (\acc (GSimplex (GBar t)) c ->
                          foldl' (\a2 v -> combAddScaled a2 c (M.singleton (GSimplex (GBar (1:v:t))) 1)) acc [1 .. m - 1])
                       t1 sub
           _ -> t1
    hFn _ _ = M.empty

-- ---------------------------------------------------------------------------
-- 3. Classifying space W-bar(A)
-- ---------------------------------------------------------------------------

wbarIsDegenAt :: AbSimplicialGroup -> Int -> [AbSm] -> Int -> Bool
wbarIsDegenAt a dim w i =
  (w !! i == abZero a (dim - 1 - i))
  && all (\t -> testBit (abDgop (w !! t)) (i - 1 - t)) [0 .. i - 1]

wbarStripS :: [AbSm] -> Int -> [AbSm]
wbarStripS w i =
  let front = [ let (nd, _) = dgopFace (i - 1 - t) (abDgop wt) in AbSm nd (abGmsm wt)
              | (t, wt) <- zip [0 .. i - 1] w ]
      back  = drop (i + 1) w
  in front ++ back

wbarNormalize :: AbSimplicialGroup -> Int -> [AbSm] -> AbSm
wbarNormalize a dim0 w0 = go dim0 w0 (dim0 - 1) []
  where
    go !curDim cur !i extracted
      | i < 0 =
          let dgop = foldl' dgopInsert 0 extracted
          in AbSm dgop (GWBar cur)
      | wbarIsDegenAt a curDim cur i =
          let cur' = wbarStripS cur i
              dim' = curDim - 1
          in go dim' cur' (min i (dim' - 1)) (i : extracted)
      | otherwise =
          go curDim cur (i - 1) extracted

wbarExpand :: AbSimplicialGroup -> Int -> AbSm -> [AbSm]
wbarExpand a dim (AbSm dgop (GWBar g0)) =
  let curDim0 = dim - popCount dgop
      step (cur, curDim) i =
        let (pre, suf) = splitAt i cur
            front = [ adegen (i - 1 - t) wt | (t, wt) <- zip [0..] pre ]
            mid   = abZero a (curDim - i)
        in (front ++ mid : suf, curDim + 1)
  in fst (foldl' step (g0, curDim0) (dgopIndices dgop))
wbarExpand _ _ ab = error ("wbarExpand: " ++ show ab)

wbar :: AbSimplicialGroup -> String -> AbSimplicialGroup
wbar a name = AbSimplicialGroup ss zeroFn addFn negFn
  where
    ssA = abSS a
    ss  = mkSimplicialSet name faceFn Nothing (GWBar [])

    faceFn i dim (GWBar w)
      | i == 0    = wbarNormalize a (dim - 1) (tail w)
      | i == dim  =
          let nw = [ aface ssA (dim - 1 - t) (dim - 1 - t) wt | (t, wt) <- zip [0 .. dim - 2] w ]
          in wbarNormalize a (dim - 1) nw
      | otherwise =
          let front  = [ aface ssA (i - 1 - t) (dim - 1 - t) wt | (t, wt) <- zip [0 .. i - 2] w ]
              d0Prev = aface ssA 0 (dim - i) (w !! (i - 1))
              mid    = abAdd a (dim - 1 - i) d0Prev (w !! i)
              back   = drop (i + 1) w
          in wbarNormalize a (dim - 1) (front ++ mid : back)
    faceFn _ _ g = error ("wbar.face: " ++ show g)

    zeroFn dim = AbSm (bit dim - 1) (GWBar [])
    addFn dim x y =
      let wx = wbarExpand a dim x
          wy = wbarExpand a dim y
      in wbarNormalize a dim [ abAdd a (dim - 1 - t) u v | (t, u, v) <- zip3 [0..] wx wy ]
    negFn dim x =
      let wx = wbarExpand a dim x
      in wbarNormalize a dim [ abNeg a (dim - 1 - t) u | (t, u) <- zip [0..] wx ]

-- | Purely combinatorial simplicial abelian group K(G, n) (cached globally).
kSimp :: Int -> Int -> AbSimplicialGroup
kSimp = memo2 $ \modulus n ->
  if n == 1
  then if modulus == 0 then kz1 else kzm1 modulus
  else
    let kPrev = kSimp modulus (n - 1)
        label = if modulus == 0
                then "K(Z," ++ show n ++ ")"
                else "K(Z/" ++ show modulus ++ "," ++ show n ++ ")"
    in wbar kPrev label

-- ---------------------------------------------------------------------------
-- 4. One-step BPL reduction C_*(W-bar(A); R) ==> B-bar(C_hat_*(A; R))
-- ---------------------------------------------------------------------------

barBasis :: ChainComplex r -> Int -> [Gen]
barBasis _ 0   = [GBarGen []]
barBasis c deg = map GBarGen (rec deg)
  where
    rec 0    = [[]]
    rec remD =
      [ (dElem, g) : rest
      | dElem <- [1 .. remD - 1]
      , g     <- basisOf c dElem
      , rest  <- rec (remD - dElem - 1)
      ]

{-# INLINABLE wbarDirectBplReduction #-}
wbarDirectBplReduction
  :: forall r. Coeff r
  => AbSimplicialGroup
  -> Reduction r
  -> AbSimplicialGroup    -- ^ W-bar(A)
  -> Maybe (Int -> Gen -> Comb r) -- ^ Optional closed-form algebraic botDiff (e.g. Cartan for K(Z/m,2))
  -> Reduction r
wbarDirectBplReduction a redA wb mFastBotDiff =
  let ssA      = abSS a
      ssWb     = abSS wb
      cxWb     = ssChainCx ssWb
      unitAHat = head (basisOf (redBot redA) 0)

      wTotalFace i dim (GCrPr aa aw)
        | i == 0 =
            let wt = wbarExpand a dim aw
                fa = abAdd a (dim - 1) (aface ssA 0 dim aa) (head wt)
                fw = wbarNormalize a (dim - 1) (tail wt)
            in makeCrPr fa fw
        | otherwise = makeCrPr (aface ssA i dim aa) (aface ssWb i dim aw)
      wTotalFace _ _ g = error ("wTotalFace: " ++ show g)

      wTot = mkSimplicialSet
               ("W(" ++ ssName ssA ++ ")")
               wTotalFace
               Nothing
               (GCrPr (AbSm 0 (ssBasepoint ssA)) (AbSm 0 (ssBasepoint ssWb)))

      ez      = composeReduction (ezReduction ssA ssWb) (tensorReduction redA (identityReduction cxWb))
      dirProd = cartesianProduct ssA ssWb

      deltaW deg (GSimplex crpr)
        | deg <= 0  = M.empty
        | otherwise =
            let fTw  = ssFace wTot    0 deg crpr
                fDir = ssFace dirProd 0 deg crpr
            in if fTw == fDir
               then M.empty
               else
                 let c1 = if abDgop fTw  == 0 then M.singleton (GSimplex (abGmsm fTw))  1 else M.empty
                     c2 = if abDgop fDir == 0 then M.singleton (GSimplex (abGmsm fDir)) 1 else M.empty
                 in combSub c1 c2
      deltaW _ g = error ("deltaW: " ++ show g)

      rTw = bpl ez deltaW (Just (ssChainCx wTot))

      hWComb dim comb =
        let zeroA = abZero a (dim + 1)
        in M.foldlWithKey'
             (\acc (GSimplex (GCrPr aa aw)) c ->
                let wt   = wbarExpand a dim aw
                    newW = wbarNormalize a (dim + 1) (aa : wt)
                    AbSm d g = makeCrPr zeroA newW
                in if d == 0 then combAddScaled acc c (M.singleton (GSimplex g) 1) else acc)
             M.empty comb

      pi0HTw :: (Int, Int, Gen, Gen) -> Comb r
      pi0HTw = memo1 $ \(deg, da, gaHat, gw) ->
        let gComb = redG rTw deg (GTensor da gaHat gw)
            hw    = hWComb deg gComb
            fHw   = fComb rTw (deg + 1) hw
        in M.foldlWithKey'
             (\acc (GTensor da2 _ gw2) c ->
                if da2 == 0 then combAddScaled acc c (M.singleton gw2 1) else acc)
             M.empty fHw

      fBpl :: Int -> Gen -> Comb r
      fBpl = memo2 $ \dim w ->
        if dim == 0
        then M.singleton (GBarGen []) 1
        else
          let dPert = cxDiff (redBot rTw) dim (GTensor 0 unitAHat w)
          in M.foldlWithKey'
               (\acc (GTensor da gaHat gw) c ->
                  if da >= 1
                  then M.foldlWithKey'
                         (\a2 (GBarGen tb) ct -> combAddScaled a2 (c * ct) (M.singleton (GBarGen ((da, gaHat) : tb)) 1))
                         acc (fBpl (dim - 1 - da) gw)
                  else acc)
               M.empty dPert

      gBpl :: Int -> Gen -> Comb r
      gBpl = memo2 $ \dim bar ->
        if dim == 0
        then M.singleton (GSimplex (GWBar [])) 1
        else case bar of
          GBarGen ((da, gaHat) : rest) ->
            let q     = dim - (da + 1)
                gRest = gBpl q (GBarGen rest)
            in M.foldlWithKey'
                 (\acc gw cw -> combAddScaled acc cw (pi0HTw (da + q, da, gaHat, gw)))
                 M.empty gRest
          _ -> error ("gBpl: " ++ show bar)

      hBpl :: Int -> Gen -> Comb r
      hBpl = memo2 $ \dim w ->
        if dim == 0
        then M.empty
        else
          let base  = pi0HTw (dim, 0, unitAHat, w)
              dPert = cxDiff (redBot rTw) dim (GTensor 0 unitAHat w)
          in M.foldlWithKey'
               (\acc (GTensor da gaHat gw) c ->
                  if da >= 1
                  then
                    let dw   = dim - 1 - da
                        hw   = hBpl dw gw
                        sign = if odd da then 1 else (-1)
                    in if M.null hw
                       then acc
                       else M.foldlWithKey'
                              (\a2 hwG ch -> combAddScaled a2 (c * sign * ch) (pi0HTw (da + dw + 1, da, gaHat, hwG)))
                              acc hw
                  else acc)
               base dPert

      botDiff = case mFastBotDiff of
        Just fast -> fast
        Nothing   -> \dim bar ->
          if dim <= 0
          then M.empty
          else
            let dTop = diffComb cxWb dim (gBpl dim bar)
            in M.foldlWithKey' (\acc w cw -> combAddScaled acc cw (fBpl (dim - 1) w)) M.empty dTop

      botCx = mkChainComplex ("B(" ++ cxName (redBot redA) ++ ")") botDiff (Just (barBasis (redBot redA)))
  in mkReduction cxWb botCx fBpl gBpl hBpl

-- | Per-coefficient-ring memoized oracle for K(G, n) reductions.
--   kRedRaw modulus n        : raw W-bar^n reduction
--   kRedCompressed mod n maxD: Morse-compressed at every W-bar stage (over Z or Z_(p)!)
data EMOracle r = EMOracle
  { emRaw        :: !(Int -> Int -> (AbSimplicialGroup, Reduction r))
  , emCompressed :: !(Int -> Int -> Int -> (AbSimplicialGroup, Reduction r))
  }

-- | Closed-form algebraic Cartan bar differential on B-bar(Cartan(Z/m, 1))
--   (zero simplices!). For K(Z, 2), B-bar(Lambda(e_1)) has identically zero differential.
binomInt :: Int -> Int -> Int
binomInt n k
  | k < 0 || k > n   = 0
  | k == 0 || k == n = 1
  | otherwise = fromInteger (product [fromIntegral (n - i) | i <- [0 .. k - 1]] `div` product [1 .. fromIntegral k])

cartanBarDiff :: Coeff r => Int -> Int -> Gen -> Comb r
cartanBarDiff 0 _ _ = M.empty  -- B-bar(Lambda(e_1)) has generators only in even degrees -> d = 0!
cartanBarDiff m _ (GBarGen bar) =
  let -- d_int : a_{2k} -> m * a_{2k-1}
      -- Note: sign convention matches wbarDirectBplReduction (verified against simplicial d_top!)
      dInt = fst $ foldl'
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
      -- d_ext : divided-power Pontryagin product a_i * a_j
      dExt = fst $ foldl'
        (\(acc, eps) (idx, ((d1, _), (d2, _))) ->
           let eps' = eps + d1 + 1
               sgn  = if odd eps' then (-1) else 1
               acc' = if odd d1 && odd d2
                      then acc
                      else
                        let j = d1 `div` 2; k = d2 `div` 2
                            coeff = binomInt (j + k) j
                            nb = take idx bar ++ (d1 + d2, GEm (d1 + d2)) : drop (idx + 2) bar
                        in combAddScaled acc (fromIntC (sgn * coeff)) (M.singleton (GBarGen nb) 1)
           in (acc', eps'))
        (dInt, 0 :: Int)
        (zip [0..] (zip bar (drop 1 bar)))
  in dExt
cartanBarDiff _ _ g = error ("cartanBarDiff: " ++ show g)

{-# INLINABLE mkEMOracle #-}
mkEMOracle :: Coeff r => Bool -> EMOracle r
mkEMOracle useFastK2 = EMOracle rawFn cmpFn
  where
    rawFn = memo2 $ \modulus n ->
      let kCurr = kSimp modulus n
      in if n == 1
         then (kCurr, if modulus == 0 then kz1Reduction kCurr else kzm1Reduction modulus kCurr)
         else
           let (kPrev, rPrev) = rawFn modulus (n - 1)
               fastDiff = if useFastK2 && n == 2 then Just (cartanBarDiff modulus) else Nothing
           in (kCurr, wbarDirectBplReduction kPrev rPrev kCurr fastDiff)

    cmpMemo = memo2 $ \(modulus, n) maxDeg ->
      let kCurr = kSimp modulus n
      in if n == 1
         then (kCurr, if modulus == 0 then kz1Reduction kCurr else kzm1Reduction modulus kCurr)
         else
           let (kPrev, rPrev) = cmpFn modulus (n - 1) (max 0 (maxDeg - 1))
               fastDiff = if useFastK2 && n == 2 then Just (cartanBarDiff modulus) else Nothing
               rRaw     = wbarDirectBplReduction kPrev rPrev kCurr fastDiff
               morseDeg = if useFastK2 && n == 2 then maxDeg + 1 else maxDeg
               morse    = morseReduceEffective (redBot rRaw) morseDeg
               rMin     = composeReduction rRaw morse
           in (kCurr, rMin)

    cmpFn modulus n maxDeg = cmpMemo (modulus, n) maxDeg

-- | Finite simplicial model of CP^k (k >= 1) inside K(Z, 2).
cpSpace :: Int -> SimplicialSet
cpSpace k
  | k < 1     = error "cpSpace: require k >= 1"
  | otherwise =
      let oracle        = mkEMOracle @Int True
          (kz2, redKz2) = emRaw oracle 0 2
          ssKz2         = abSS kz2
          topDeg        = 2 * k
          topBar        = GBarGen (replicate k (1, GEm 1))
          topCyc        = redG redKz2 topDeg topBar
          initSeeds     = [ g | GSimplex g <- M.keys topCyc ]
          closeDim d mp
            | d <= 0    = mp
            | otherwise =
                let gs  = M.findWithDefault S.empty d mp
                    mp' = S.foldl' (addFacesOf d) mp gs
                in closeDim (d - 1) mp'
          addFacesOf d mp g =
            foldl'
              (\acc i ->
                 let AbSm dg f = ssFace ssKz2 i d g
                     fDim      = (d - 1) - popCount dg
                 in M.insertWith S.union fDim (S.singleton f) acc)
              mp
              [0 .. d]
          closedMap = closeDim topDeg (M.singleton topDeg (S.fromList initSeeds))
          basisFn d = S.toList (M.findWithDefault S.empty d closedMap)
      in mkSimplicialSet
           ("CP^" ++ show k)
           (ssFace ssKz2)
           (Just basisFn)
           (ssBasepoint ssKz2)

-- | Attach a Moore 3-cell of degree m >= 2 onto the generating 2-sphere e_1 of CP^k:
--   attachMooreToCP k m = CP^k cup_{m * i_2} e^3.
--   - k = 2, m = 2^r: unstable Chang complex C_4^r = M(Z/2^r, 2) cup_{i_2 eta} e^4.
--     Suspending once gives the elementary Chang complex C_5^r = M(Z/2^r, 3) cup_{i_3 eta} e^5!
--   - k = 3, m = 3:   3-torsion A_2^4 complex with P^1 /= 0; suspending once gives
--     Sigma(CP^3 cup_{3 i_2} e^3) =~_(3) S^5 v (M(Z/3, 3) cup_{i_3 alpha_1} e^7)!
attachMooreToCP :: Int -> Int -> SimplicialSet
attachMooreToCP k m
  | k < 1 || m < 2 = error "attachMooreToCP: require k >= 1, m >= 2"
  | otherwise =
      let cpk = cpSpace k
          bp  = ssBasepoint cpk
          -- Generating 2-simplex e_1 of CP^k = GWBar [AbSm 0 (GBar [1]), AbSm 0 (GBar [])]
          e1  = GWBar [AbSm 0 (GBar [1]), AbSm 0 (GBar [])]
          tagA j = 20000 + j   -- j = 2..m-1 (a_1 is e1!)
          tagB j = 30000 + j   -- j = 1..m-1
          aSimp 1 = e1
          aSimp j = GBase (tagA j)
          degen1  = 1 :: Int   -- s_0(*) in dim 1
          degen2  = 3 :: Int   -- s_1 s_0(*) in dim 2

          basisFn d =
            let baseCP = case ssBasis cpk of
                  Just bf -> bf d
                  Nothing -> []
            in case d of
                 2 -> baseCP ++ [ GBase (tagA j) | j <- [2 .. m - 1] ]
                 3 -> baseCP ++ [ GBase (tagB j) | j <- [1 .. m - 1] ]
                 _ -> baseCP

          faceFn i dim g = case g of
            GBase tag
              | dim == 2 && tag >= 20000 && tag < 30000 -> AbSm degen1 bp
              | dim == 3 && tag >= 30000 ->
                  let j = tag - 30000
                  in if j < m - 1
                     then case i of
                            0 -> AbSm 0 e1
                            1 -> AbSm 0 (aSimp (j + 1))
                            2 -> AbSm 0 (aSimp j)
                            _ -> AbSm degen2 bp
                     else case i of
                            0 -> AbSm 0 e1
                            2 -> AbSm 0 (aSimp (m - 1))
                            _ -> AbSm degen2 bp
            _ -> ssFace cpk i dim g
      in mkSimplicialSet ("CP^" ++ show k ++ "_cup_" ++ show m) faceFn (Just basisFn) bp

-- | Unstable Chang-type 3-cell complex C_4^r = CP^2 cup_{2^r * i_2} e^3 = M(Z/2^r, 2) cup_{i_2 eta} e^4.
changC4 :: Int -> SimplicialSet
changC4 r
  | r < 1     = error "changC4: require r >= 1"
  | otherwise =
      let sp = attachMooreToCP 2 (bit r)
      in sp { ssName = "C_4^" ++ show r }

-- | Truncated real projective space RP^b / RP^a (1 <= a < b) as an exact subquotient
--   of K(Z/2, 1) with ONLY (b - a + 1) non-degenerate simplices total!
--   - rpTruncated 2 5 = RP^5 / RP^2 =~ C_5^1 (4 simplices!)
--   - rpTruncated 2 6 = RP^6 / RP^2 =~ C_5^{1,1} (4-cell Chang complex, 5 simplices!)
--   - rpTruncated 2 7 = RP^7 / RP^2 (5-cell A_3^4 complex, 6 simplices!)
--   - rpTruncated 1 4 = RP^4 / RP^1 (n=2 unstable complex, 4 simplices!)
rpTruncated :: Int -> Int -> SimplicialSet
rpTruncated a b
  | a < 1 || b <= a = error "rpTruncated: require 1 <= a < b"
  | otherwise =
      let k2 = abSS (kzm1 2)
          bp = ssBasepoint k2
          basisFn d
            | d == 0            = [bp]
            | d > a && d <= b   = [GBar (replicate d 1)]
            | otherwise         = []
          faceFn i dim g =
            let AbSm dg f = ssFace k2 i dim g
                fDim      = (dim - 1) - popCount dg
            in if fDim > 0 && fDim <= a
               then AbSm (bit (dim - 1) - 1) bp
               else AbSm dg f
      in mkSimplicialSet ("RP^" ++ show b ++ "/RP^" ++ show a) faceFn (Just basisFn) bp

-- ---------------------------------------------------------------------------
-- 5. Universal simplicial twisting operator tau_tilde : B_q -> K(G, m-1)_{q-1}
-- ---------------------------------------------------------------------------

extractFaceByVertices :: SimplicialSet -> Int -> AbSm -> [Int] -> AbSm
extractFaceByVertices ss dim ab verts = go dim ab dim
  where
    go _    cur j | j < 0 = cur
    go cDim cur j
      | j `elem` verts = go cDim cur (j - 1)
      | otherwise      = go (cDim - 1) (aface ss j cDim cur) (j - 1)

classifyCocycleOnDelta :: Int -> Int -> Int -> ([Int] -> Int) -> AbSm
classifyCocycleOnDelta r q modulus cocOnVerts
  | q < r     = abZero kR q
  | r == 1    =
      let vals = [ let v = cocOnVerts [t, t + 1]
                   in if modulus > 0 then v `mod` modulus else v
                 | t <- [0 .. q - 1] ]
      in normalizeBarTuple vals
  | otherwise =
      let kPrev  = kSimp modulus (r - 1)
          coords =
            [ let d = q - s
              in if d - 1 < r - 1
                 then abZero kPrev (d - 1)
                 else
                   let deriv verts =
                         let shifted = map (+ (s + 1)) verts
                             v1 = cocOnVerts (s : shifted)
                             v2 = if head verts == 0 then 0 else cocOnVerts ((s + 1) : shifted)
                             df = v1 - v2
                         in if modulus > 0 then df `mod` modulus else df
                   in classifyCocycleOnDelta (r - 1) (d - 1) modulus deriv
            | s <- [0 .. q - 1]
            ]
      in wbarNormalize kPrev q coords
  where
    kR = kSimp modulus r

cocycleToTwistingOperator
  :: SimplicialSet
  -> Int
  -> Int
  -> (Gmsm -> Int)
  -> (Int -> AbSm -> AbSm)
cocycleToTwistingOperator b m modulus cocOnGmsm =
  let r  = m - 1
      kR = kSimp modulus r
      evalTau (AbSm 0 g) =
        let v = cocOnGmsm g
        in if modulus > 0 then v `mod` modulus else v
      evalTau _ = 0

      twistMemo = memo2 $ \q abB ->
        let tauVerts = memo1 $ \vertsInB ->
              evalTau (extractFaceByVertices b q abB vertsInB)
            derivB verts =
              let shifted = map (+ 1) verts
                  v1 = tauVerts (0 : shifted)
                  v2 = if head verts == 0 then 0 else tauVerts (1 : shifted)
                  df = v1 - v2
              in if modulus > 0 then df `mod` modulus else df
        in classifyCocycleOnDelta r (q - 1) modulus derivB
  in \q abB ->
       if q < m || testBit (abDgop abB) 0
       then abZero kR (q - 1)
       else twistMemo q abB
