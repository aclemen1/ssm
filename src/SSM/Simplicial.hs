{-# LANGUAGE BangPatterns #-}

module SSM.Simplicial
  ( -- * Degeneracy bitmask arithmetic
    dgopIndices
  , dgopInsert
  , dgopCompose
  , dgopFace
  , extractCommonDgop
  , shufflesMasks
    -- * Simplicial sets and standard spaces
  , SimplicialSet (..)
  , mkSimplicialSet
  , ssChainCx
  , aface
  , adegen
  , degenMask
  , makeCrPr
  , verifySimplicialIdentities
  , sphere
  , mooreSpace
  , wedge
  , suspend
  , cartesianProduct
    -- * Eilenberg-Zilber and twisted Eilenberg-Zilber reductions (polymorphic in Coeff r)
  , ezReduction
  , ezTwistedReduction
  ) where

import Data.Bits
import Data.Map.Strict qualified as M
import SSM.Chain

-- ---------------------------------------------------------------------------
-- 1. Bitmask degeneracy operators (s_{i_k} ... s_{i_1}, i_k > ... > i_1 >= 0)
-- ---------------------------------------------------------------------------

dgopIndices :: Int -> [Int]
dgopIndices = go 0
  where
    go _  0 = []
    go !i m
      | testBit m 0 = i : go (i + 1) (m `shiftR` 1)
      | otherwise   =     go (i + 1) (m `shiftR` 1)

dgopInsert :: Int -> Int -> Int
dgopInsert dgop i =
  let lowMask = bit i - 1
      low     = dgop .&. lowMask
      high    = dgop .&. complement lowMask
  in (high `shiftL` 1) .|. bit i .|. low

dgopCompose :: Int -> Int -> Int
dgopCompose d1 d2 = foldl' dgopInsert d2 (dgopIndices d1)

dgopFace :: Int -> Int -> (Int, Int)
dgopFace i 0    = (0, i)
dgopFace i dgop = go (reverse (dgopIndices dgop)) i 0
  where
    go []     !curI !acc = (acc, curI)
    go (b:bs) !curI !acc
      | curI < b                   = go bs curI (acc .|. bit (b - 1))
      | curI == b || curI == b + 1 =
          let rest = foldl' (\a r -> a .|. bit r) acc bs
          in (rest, -1)
      | otherwise                  = go bs (curI - 1) (acc .|. bit b)

extractCommonDgop :: Int -> Int -> (Int, Int, Int)
extractCommonDgop d1 d2 =
  let common = d1 .&. d2
  in if common == 0
     then (0, d1, d2)
     else go (d1 .|. d2) 0 0 0 0
  where
    common = d1 .&. d2
    go 0 !_ !_ !r1 !r2 = (common, r1, r2)
    go m !b !sh !r1 !r2
      | testBit common b = go (m `shiftR` 1) (b + 1) (sh + 1) r1 r2
      | otherwise =
          let r1' = if testBit d1 b then r1 .|. bit (b - sh) else r1
              r2' = if testBit d2 b then r2 .|. bit (b - sh) else r2
          in go (m `shiftR` 1) (b + 1) sh r1' r2'

shufflesMasks :: Int -> Int -> [(Int, Int, Int)]
shufflesMasks = memo2 $ \p q ->
  let n    = p + q
      full = bit n - 1
      combs 0 _  = [[]]
      combs _ [] = []
      combs k (x:xs) = map (x:) (combs (k - 1) xs) ++ combs k xs
      mk mu =
        let (maskMu, inv) = foldl' (\(mm, iv) (r, pos) -> (mm .|. bit pos, iv + pos - r)) (0, 0) (zip [0..] mu)
            maskNu = full `xor` maskMu
            sgn    = if odd inv then -1 else 1
        in (sgn, maskMu, maskNu)
  in map mk (combs p [0 .. n - 1])

-- ---------------------------------------------------------------------------
-- 2. Simplicial sets (purely combinatorial; chain complex polymorphic in Coeff r)
-- ---------------------------------------------------------------------------

data SimplicialSet = SimplicialSet
  { ssName      :: !String
  , ssFace      :: !(Int -> Int -> Gmsm -> AbSm)
  , ssBasis     :: !(Maybe (Int -> [Gmsm]))
  , ssBasepoint :: !Gmsm
  }

mkSimplicialSet
  :: String
  -> (Int -> Int -> Gmsm -> AbSm)
  -> Maybe (Int -> [Gmsm])
  -> Gmsm
  -> SimplicialSet
mkSimplicialSet name rawFace rawBasis bp =
  let faceMemo = memo2 $ \(i, dim) g -> rawFace i dim g
      faceFn i dim g = faceMemo (i, dim) g
  in SimplicialSet name faceFn rawBasis bp

{-# INLINABLE ssChainCx #-}
ssChainCx :: Coeff r => SimplicialSet -> ChainComplex r
ssChainCx ss =
  let diffFn deg (GSimplex gmsm)
        | deg <= 0  = M.empty
        | otherwise = foldl' step M.empty [0 .. deg]
        where
          step acc i =
            let AbSm d f = ssFace ss i deg gmsm
            in if d == 0
               then let sgn = if odd i then (-1) else 1
                    in combAddScaled acc sgn (M.singleton (GSimplex f) 1)
               else acc
      diffFn _ g = error ("SimplicialSet.diff: expected GSimplex, got " ++ show g)
      cxBasisFn = fmap (\bf deg -> map GSimplex (bf deg)) (ssBasis ss)
  in mkChainComplex ("C_*(" ++ ssName ss ++ ")") diffFn cxBasisFn

aface :: SimplicialSet -> Int -> Int -> AbSm -> AbSm
aface ss i dim (AbSm 0 g)    = ssFace ss i dim g
aface ss i dim (AbSm dgop g) =
  let (newDgop, newI) = dgopFace i dgop
  in if newI == -1
     then AbSm newDgop g
     else
       let gmsmDim = dim - popCount dgop
           AbSm idg ig = ssFace ss newI gmsmDim g
       in AbSm (dgopCompose newDgop idg) ig

adegen :: Int -> AbSm -> AbSm
adegen i (AbSm d g) = AbSm (dgopInsert d i) g

degenMask :: Int -> AbSm -> AbSm
degenMask 0 ab         = ab
degenMask m (AbSm d g) = AbSm (dgopCompose m d) g

makeCrPr :: AbSm -> AbSm -> AbSm
makeCrPr (AbSm d1 g1) (AbSm d2 g2) =
  let (common, r1, r2) = extractCommonDgop d1 d2
  in AbSm common (GCrPr (AbSm r1 g1) (AbSm r2 g2))

verifySimplicialIdentities :: SimplicialSet -> Int -> Int
verifySimplicialIdentities ss maxDim = case ssBasis ss of
  Nothing -> error ("verifySimplicialIdentities: " ++ ssName ss ++ " is not effective")
  Just bf ->
    let checks =
          [ (dim, g, i, j, lhs, rhs)
          | dim <- [2 .. maxDim]
          , g   <- bf dim
          , i   <- [0 .. dim - 1]
          , j   <- [i + 1 .. dim]
          , let lhs = aface ss i (dim - 1) (ssFace ss j dim g)
          , let rhs = aface ss (j - 1) (dim - 1) (ssFace ss i dim g)
          ]
        bad = filter (\(_, _, _, _, l, r) -> l /= r) checks
    in case bad of
         [] -> length checks
         ((dim, g, i, j, l, r):_) ->
           error ("[" ++ ssName ss ++ "] d_" ++ show i ++ " d_" ++ show j
                  ++ " /= d_" ++ show (j - 1) ++ " d_" ++ show i
                  ++ " at dim " ++ show dim ++ " on " ++ show g
                  ++ ": " ++ show l ++ " /= " ++ show r)

sphere :: Int -> SimplicialSet
sphere n = mkSimplicialSet ("S^" ++ show n) faceFn (Just basisFn) (GBase 0)
  where
    allDegen = bit (n - 1) - 1
    basisFn 0 = [GBase 0]
    basisFn d | d == n    = [GBase n]
              | otherwise = []
    faceFn _ _ _ = AbSm allDegen (GBase 0)

mooreSpace :: Int -> Int -> SimplicialSet
mooreSpace m n | m >= 2 && n >= 2 =
  mkSimplicialSet ("M(Z/" ++ show m ++ "," ++ show n ++ ")") faceFn (Just basisFn) (GBase 0)
  where
    degenN   = bit (n - 1) - 1
    degenNp1 = bit n - 1
    tagA r   = 1000 * n + r
    tagB r   = 1000 * (n + 1) + r

    basisFn 0 = [GBase 0]
    basisFn d
      | d == n     = [ GBase (tagA r) | r <- [1 .. m - 1] ]
      | d == n + 1 = [ GBase (tagB r) | r <- [1 .. m - 1] ]
      | otherwise  = []

    faceFn i dim (GBase tag)
      | dim == n = AbSm degenN (GBase 0)
      | dim == n + 1 =
          let r = tag - 1000 * (n + 1)
          in if r < m - 1
             then case i of
                    0 -> AbSm 0 (GBase (tagA 1))
                    1 -> AbSm 0 (GBase (tagA (r + 1)))
                    2 -> AbSm 0 (GBase (tagA r))
                    _ -> AbSm degenNp1 (GBase 0)
             else case i of
                    0 -> AbSm 0 (GBase (tagA 1))
                    2 -> AbSm 0 (GBase (tagA (m - 1)))
                    _ -> AbSm degenNp1 (GBase 0)
      | otherwise = error ("mooreSpace: unexpected face at dim " ++ show dim)
    faceFn _ _ _ = error "mooreSpace: unexpected gmsm"
mooreSpace m n = error ("mooreSpace: require m >= 2 and n >= 2, got " ++ show (m, n))

-- | Wedge sum X v Y of two pointed simplicial sets (identifying their basepoints).
wedge :: SimplicialSet -> SimplicialSet -> SimplicialSet
wedge x y =
  mkSimplicialSet
    ("(" ++ ssName x ++ " v " ++ ssName y ++ ")")
    faceFn
    basisFn
    (GBase 0)
  where
    bpX = ssBasepoint x
    bpY = ssBasepoint y
    mapL (AbSm d g) = if g == bpX then AbSm d (GBase 0) else AbSm d (GWedgeL g)
    mapR (AbSm d g) = if g == bpY then AbSm d (GBase 0) else AbSm d (GWedgeR g)

    faceFn i dim (GWedgeL g) = mapL (ssFace x i dim g)
    faceFn i dim (GWedgeR g) = mapR (ssFace y i dim g)
    faceFn _ _   g           = error ("wedge.face: unexpected " ++ show g)

    basisFn = case (ssBasis x, ssBasis y) of
      (Just bx, Just by) -> Just $ \dim ->
        if dim == 0
        then [GBase 0]
        else map GWedgeL (filter (/= bpX) (bx dim))
          ++ map GWedgeR (filter (/= bpY) (by dim))
      _ -> Nothing

-- | Reduced simplicial suspension Sigma X = CX / X (zero simplex blow-up!).
--   For any reduced 1-connected simplicial set X, (Sigma X)_q = { sigma(x) : x in X_{q-1} \ {*} }
--   with d_0(sigma(x)) = s_{all}(*) and d_i(sigma(x)) = s_{dgop << 1}(sigma(d_{i-1}(x))) for i >= 1.
suspend :: SimplicialSet -> SimplicialSet
suspend x =
  mkSimplicialSet
    ("Sigma(" ++ ssName x ++ ")")
    faceFn
    basisFn
    (GBase 0)
  where
    bpX = ssBasepoint x
    faceFn i dim (GSusp gx)
      | i == 0    = AbSm (bit (dim - 1) - 1) (GBase 0)
      | otherwise =
          let AbSm d fy = ssFace x (i - 1) (dim - 1) gx
          in if fy == bpX
             then AbSm (bit (dim - 1) - 1) (GBase 0)
             else AbSm (d `shiftL` 1) (GSusp fy)
    faceFn _ _ g = error ("suspend.face: unexpected " ++ show g)

    basisFn = case ssBasis x of
      Just bx -> Just $ \dim ->
        if dim == 0
        then [GBase 0]
        else map GSusp (filter (/= bpX) (bx (dim - 1)))
      Nothing -> Nothing

cartesianProduct :: SimplicialSet -> SimplicialSet -> SimplicialSet
cartesianProduct x y =
  mkSimplicialSet
    ("(" ++ ssName x ++ " x " ++ ssName y ++ ")")
    faceFn
    basisFn
    (GCrPr (AbSm 0 (ssBasepoint x)) (AbSm 0 (ssBasepoint y)))
  where
    faceFn i dim (GCrPr ax ay) = makeCrPr (aface x i dim ax) (aface y i dim ay)
    faceFn _ _   g             = error ("cartesianProduct.face: " ++ show g)

    basisFn = case (ssBasis x, ssBasis y) of
      (Just bx, Just by) -> Just $ \dim ->
        [ GCrPr (AbSm m1 gx) (AbSm m2 gy)
        | m1 <- [0 .. bit dim - 1]
        , let dx = dim - popCount m1
        , gx <- bx dx
        , m2 <- [0 .. bit dim - 1]
        , (m1 .&. m2) == 0
        , let dy = dim - popCount m2
        , gy <- by dy
        ]
      _ -> Nothing

-- ---------------------------------------------------------------------------
-- 3. Eilenberg-Zilber reduction: C_*(X x Y; R) ==> C_*(X; R) (x) C_*(Y; R)
-- ---------------------------------------------------------------------------

faceAtKTimes :: SimplicialSet -> Int -> AbSm -> Int -> Int -> AbSm
faceAtKTimes _  _   ab _   0 = ab
faceAtKTimes ss dim ab idx k = faceAtKTimes ss (dim - 1) (aface ss idx dim ab) idx (k - 1)

{-# INLINABLE ezReduction #-}
ezReduction :: Coeff r => SimplicialSet -> SimplicialSet -> Reduction r
ezReduction x y = mkReduction top bot fAW gEML hShih
  where
    xy  = cartesianProduct x y
    top = ssChainCx xy
    bot = tensorComplex (ssChainCx x) (ssChainCx y)

    fAW deg (GSimplex (GCrPr ax ay)) =
      let xFront = reverse (scanl (\cur p -> aface x (p + 1) (p + 1) cur) ax [deg - 1, deg - 2 .. 0])
          yBack  = scanl (\cur p -> aface y 0 (deg - p) cur) ay [0 .. deg - 1]
      in foldl' step M.empty (zip3 [0 .. deg] xFront yBack)
      where
        step acc (p, AbSm 0 gx, AbSm 0 gy) =
          combAddScaled acc 1 (M.singleton (GTensor p (GSimplex gx) (GSimplex gy)) 1)
        step acc _ = acc
    fAW _ g = error ("fAW: " ++ show g)

    gEML deg (GTensor p (GSimplex gx) (GSimplex gy)) =
      let q = deg - p
      in foldl'
           (\acc (sgn, maskMu, maskNu) ->
              combAddScaled acc (fromIntC sgn) (M.singleton (GSimplex (GCrPr (AbSm maskNu gx) (AbSm maskMu gy))) 1))
           M.empty
           (shufflesMasks p q)
    gEML _ g = error ("gEML: " ++ show g)

    hShih deg (GSimplex (GCrPr ax ay))
      | deg <= 0  = M.empty
      | otherwise =
          let xLast = scanl (\cur q -> aface x (deg - q + 1) (deg - q + 1) cur) ax [1 .. deg - 1]
          in foldl'
               (\acc (q, xq) ->
                  let m = deg - 1 - q
                  in foldl'
                       (\acc2 p ->
                          let k        = m - p
                              yp       = faceAtKTimes y deg ay (k + 1) p
                              baseSign = if odd (k + 1) then (-1) else 1
                          in foldl'
                               (\acc3 (shSign, maskAlpha, maskBeta) ->
                                  let mx = (maskBeta `shiftL` (k + 1)) .|. bit k
                                      my = maskAlpha `shiftL` (k + 1)
                                      AbSm d resG = makeCrPr (degenMask mx xq) (degenMask my yp)
                                  in if d == 0
                                     then combAddScaled acc3 (fromIntC (baseSign * shSign)) (M.singleton (GSimplex resG) 1)
                                     else acc3)
                               acc2
                               (shufflesMasks (p + 1) q))
                       acc
                       [0 .. m])
               M.empty
               (zip [0 .. deg - 1] xLast)
    hShih _ g = error ("hShih: " ++ show g)

{-# INLINABLE ezTwistedReduction #-}
ezTwistedReduction
  :: Coeff r
  => SimplicialSet
  -> SimplicialSet
  -> Reduction r
  -> Reduction r
  -> SimplicialSet
  -> Reduction r
ezTwistedReduction b f redB redF twistedE =
  let ez      = ezReduction b f
      redProd = composeReduction ez (tensorReduction redB redF)
      dirProd = cartesianProduct b f
      deltaTop deg (GSimplex crpr)
        | deg <= 0  = M.empty
        | otherwise =
            let fTw  = ssFace twistedE 0 deg crpr
                fDir = ssFace dirProd  0 deg crpr
            in if fTw == fDir
               then M.empty
               else
                 let cTw  = if abDgop fTw  == 0 then M.singleton (GSimplex (abGmsm fTw))  1 else M.empty
                     cDir = if abDgop fDir == 0 then M.singleton (GSimplex (abGmsm fDir)) 1 else M.empty
                 in combSub cTw cDir
      deltaTop _ g = error ("ezTwistedReduction.deltaTop: " ++ show g)
  in bpl redProd deltaTop (Just (ssChainCx twistedE))
