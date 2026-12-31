{-# LANGUAGE BangPatterns #-}

module SSM.Spectral
  ( FiltGen (..)
  , FilteredCx (..)
  , PageGroup (..)
  , DiffEntry (..)
  , ZigZagWitness (..)
  , SpectralReport (..)
  , fromTensorComplex
  , verifyFilteredCx
  , computeSpectralSequence
  , showPageGroup
  , renderFilteredSpectralLean
  ) where

import Data.List (intercalate, nub, sort)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as M
import SSM.Chain
import SSM.SNF
import Text.Printf (printf)

-- ---------------------------------------------------------------------------
-- 1. Finite filtered chain complexes over Z
-- ---------------------------------------------------------------------------

data FiltGen = FiltGen
  { fgP     :: !Int    -- ^ Filtration degree p
  , fgQ     :: !Int    -- ^ Complementary degree q (total degree n = p + q)
  , fgLabel :: !String -- ^ Human-readable label
  } deriving (Eq, Show)

data FilteredCx = FilteredCx
  { fcName   :: !String
  , fcGens   :: ![FiltGen]
  , fcDiff   :: ![(Int, Int, Integer)]  -- ^ (row i, col j, coeff c): c * e_i in d(e_j)
  , fcMaxDeg :: !Int
  } deriving (Eq, Show)

-- | Extract the exact Serre-filtered chain complex from any BPL-perturbed
--   tensor reduction bottom complex (`GTensor p gB gF` has filtration `p`).
fromTensorComplex :: String -> ChainComplex Int -> Int -> FilteredCx
fromTensorComplex name cx maxDeg =
  let degGens =
        [ (n, idx, g, filtOf n g)
        | n <- [0 .. maxDeg]
        , (idx, g) <- zip [0 :: Int ..] (basisOf cx n)
        ]
      indexed = zip [0 :: Int ..] degGens
      genToId = M.fromList [ ((n, g), gid) | (gid, (n, _, g, _)) <- indexed ]
      fGens   = [ FiltGen p (n - p) (show g) | (_, (n, _, g, p)) <- indexed ]
      entries =
        [ (rowId, colId, fromIntegral c)
        | (colId, (n, _, g, _)) <- indexed
        , n > 0
        , (tgt, c) <- M.toList (cxDiff cx n g)
        , c /= 0
        , Just rowId <- [M.lookup (n - 1, tgt) genToId]
        ]
  in FilteredCx name fGens entries maxDeg
  where
    filtOf _ (GTensor p _ _) = p
    filtOf n _               = n

-- | Verify d(F_p) <= F_p, deg(d) = -1, and d^2 = 0 on the filtered complex.
verifyFilteredCx :: FilteredCx -> Either String ()
verifyFilteredCx fc = do
  let nGens = length (fcGens fc)
      gs    = fcGens fc
  mapM_ (\(i, j, c) ->
    if c == 0 then pure ()
    else if i < 0 || i >= nGens || j < 0 || j >= nGens
         then Left "Index out of bounds in fcDiff"
         else
           let gi = gs !! i
               gj = gs !! j
           in if fgP gi > fgP gj
              then Left (printf "Filtration violation: (%d,%d) -> (%d,%d)" (fgP gj) (fgQ gj) (fgP gi) (fgQ gi))
              else if fgP gi + fgQ gi + 1 /= fgP gj + fgQ gj
              then Left "Total degree violation in fcDiff"
              else pure ()) (fcDiff fc)
  -- Check d^2 = 0
  let colsMap = M.fromListWith (M.unionWith (+))
                  [ (j, M.singleton i c) | (i, j, c) <- fcDiff fc, c /= 0 ]
      applyD v = M.filter (/= 0) $
        M.foldlWithKey' (\acc j cj ->
          case M.lookup j colsMap of
            Nothing  -> acc
            Just col -> M.unionWith (+) acc (M.map (* cj) col)) M.empty v
  mapM_ (\j ->
    let dj  = M.findWithDefault M.empty j colsMap
        ddj = applyD dj
    in if M.null ddj
       then pure ()
       else Left ("d^2 /= 0 on generator " ++ show j ++ ": " ++ show (M.toList ddj))) [0 .. nGens - 1]

-- ---------------------------------------------------------------------------
-- 2. Exact integer linear algebra helpers for spectral sequences
-- ---------------------------------------------------------------------------

matVec :: Matrix -> [Integer] -> [Integer]
matVec rows v = [ sum (zipWith (*) row v) | row <- rows ]

matMul :: Matrix -> Matrix -> Matrix
matMul a b
  | null a || null b = []
  | otherwise =
      let colsB = transposeMat b
      in [ [ sum (zipWith (*) row col) | col <- colsB ] | row <- a ]

transposeMat :: Matrix -> Matrix
transposeMat [] = []
transposeMat ([] : _) = []
transposeMat m = map head m : transposeMat (map tail m)

-- | Basis of a sub-degree F_p C_n as sorted global generator indices.
filtBasis :: FilteredCx -> Int -> Int -> [Int]
filtBasis fc n p =
  [ idx
  | (idx, g) <- zip [0 ..] (fcGens fc)
  , fgP g + fgQ g == n
  , fgP g <= p
  ]

-- | Basis of C_{n-1} / F_{pCut} C_{n-1} (generators of total degree n-1 with filtration > pCut).
quotBasis :: FilteredCx -> Int -> Int -> [Int]
quotBasis fc deg pCut =
  [ idx
  | (idx, g) <- zip [0 ..] (fcGens fc)
  , fgP g + fgQ g == deg
  , fgP g > pCut
  ]

-- | Dense integer matrix of d : span(srcIds) -> span(tgtIds).
subDiffMatrix :: Map (Int, Int) Integer -> [Int] -> [Int] -> Matrix
subDiffMatrix dMap tgtIds srcIds =
  [ [ M.findWithDefault 0 (i, j) dMap | j <- srcIds ] | i <- tgtIds ]

-- | Lattice Z^r_{p,q} = { z in F_p C_n | d(z) in F_{p-r} C_{n-1} }.
--   Stored with:
--   - `zAmbient`: ambient basis ids (F_p C_n)
--   - `zBasisCols`: columns of ambient coordinates of a Z-basis of Z^r_{p,q}
--   - `zCoordMap`: matrix mapping any ambient vector v in Z^r_{p,q} to its coordinates in `zBasisCols`
data ZLattice = ZLattice
  { zAmbient   :: ![Int]
  , zBasisCols :: ![[Integer]]  -- ^ Each column has length (length zAmbient)
  , zCoordMap  :: !Matrix       -- ^ (dimZ x length zAmbient)
  } deriving (Show)

computeZLattice :: FilteredCx -> Map (Int, Int) Integer -> Int -> Int -> Int -> ZLattice
computeZLattice fc dMap n p r
  | p < 0 || n < 0 = ZLattice [] [] []
  | otherwise =
      let amb = filtBasis fc n p
          m   = length amb
      in if m == 0
         then ZLattice [] [] []
         else
           let tgt = if n == 0 then [] else quotBasis fc (n - 1) (p - r)
           in if null tgt
              then
                let eye = [ [ if i == j then 1 else 0 | j <- [0 .. m - 1] ] | i <- [0 .. m - 1] ]
                in ZLattice amb eye eye
              else
                let mat = subDiffMatrix dMap tgt amb
                    (cert, _) = smithNormalFormWithCert (length tgt) m mat
                    rk = length (filter (/= 0) (certDiag cert))
                    vCols = transposeMat (certV cert)
                    kerCols = drop rk vCols
                    coordRows = drop rk (certVInv cert)
                in ZLattice amb kerCols coordRows

-- | Embed a vector supported on `subIds` into `supIds` (assuming subIds subset of supIds).
embedVec :: [Int] -> [Int] -> [Integer] -> [Integer]
embedVec subIds supIds vec =
  let m = M.fromList (zip subIds vec)
  in [ M.findWithDefault 0 idx m | idx <- supIds ]

-- | Apply global d to a vector supported on `srcIds`, collecting coordinates on `tgtIds`.
applySubDiff :: Map (Int, Int) Integer -> [Int] -> [Int] -> [Integer] -> [Integer]
applySubDiff dMap srcIds tgtIds vec =
  let mat = subDiffMatrix dMap tgtIds srcIds
  in matVec mat vec

-- ---------------------------------------------------------------------------
-- 3. Exact Page E_r^{p,q} and differential d_r with zig-zag witnesses
-- ---------------------------------------------------------------------------

data PageGroup = PageGroup
  { pgModuli   :: ![Integer]      -- ^ 0 for Z, d >= 2 for Z/dZ
  , pgRepAmb   :: ![[Integer]]    -- ^ Ambient F_p C_n zig-zag representatives for each generator
  , pgAmbIds   :: ![Int]          -- ^ Global generator indices of F_p C_n
  , pgProjRows :: !Matrix         -- ^ Maps ambient vector in Z^r_{p,q} -> coordinates in E_r^{p,q}
  } deriving (Show)

showPageGroup :: PageGroup -> String
showPageGroup pg =
  case pgModuli pg of
    [] -> "0"
    ms -> intercalate " + " (map showFactor ms)
  where
    showFactor 0 = "Z"
    showFactor d = "Z/" ++ show d

computePageGroup
  :: FilteredCx
  -> Map (Int, Int) Integer
  -> Int -> Int -> Int
  -> (ZLattice, PageGroup)
computePageGroup fc dMap p q r =
  let n    = p + q
      zLat = computeZLattice fc dMap n p r
      dimZ = length (zBasisCols zLat)
  in if dimZ == 0
     then (zLat, PageGroup [] [] (zAmbient zLat) [])
     else
       let -- Denominator 1: Z^{r-1}_{p-1, q+1} embedded into F_p C_n
           zPrev = if p <= 0
                   then ZLattice [] [] []
                   else computeZLattice fc dMap n (p - 1) (r - 1)
           prevGensAmb = map (embedVec (zAmbient zPrev) (zAmbient zLat)) (zBasisCols zPrev)

           -- Denominator 2: d(Z^{r-1}_{p+r-1, q-r+2}) in F_p C_n (degree n+1 -> n)
           zUp = if n >= fcMaxDeg fc
                 then ZLattice [] [] []
                 else computeZLattice fc dMap (n + 1) (p + r - 1) (r - 1)
           upImgAmb = map (applySubDiff dMap (zAmbient zUp) (zAmbient zLat)) (zBasisCols zUp)

           denomAmb = prevGensAmb ++ upImgAmb
           -- Express each denominator generator in the Z-basis of Z^r_{p,q}
           denomColsZ = map (matVec (zCoordMap zLat)) denomAmb
       in if null denomColsZ
          then
            let moduli = replicate dimZ 0
            in (zLat, PageGroup moduli (zBasisCols zLat) (zAmbient zLat) (zCoordMap zLat))
          else
            let relMat = transposeMat denomColsZ  -- (dimZ x numDenom)
                (cert, _) = smithNormalFormWithCert dimZ (length denomColsZ) relMat
                uMat    = certU cert
                uInvCol = transposeMat (certUInv cert)  -- columns of U^{-1} in Z-basis coords
                diag    = certDiag cert
                -- For each row i in [0 .. dimZ-1]:
                -- if i < length diag and diag!!i == 1 -> killed (trivial)
                -- if i < length diag and diag!!i >= 2 -> Z / (diag!!i)
                -- else -> Z (modulus 0)
                surviving =
                  [ (i, modI)
                  | i <- [0 .. dimZ - 1]
                  , let modI = if i < length diag then diag !! i else 0
                  , modI /= 1
                  ]
                moduli = map snd surviving
                -- Ambient representative for surviving generator i: M_Z * (col i of U^{-1})
                mZMat  = transposeMat (zBasisCols zLat) -- (lenAmb x dimZ)
                reps   = [ matVec mZMat (uInvCol !! i) | (i, _) <- surviving ]
                -- Projection row in ambient coords: (row i of U) * zCoordMap
                uSub   = [ uMat !! i | (i, _) <- surviving ]
                projM  = matMul uSub (zCoordMap zLat)
            in (zLat, PageGroup moduli reps (zAmbient zLat) projM)

-- | A non-zero differential d_r(gen_j) = sum c_i gen'_i with its explicit zig-zag witness.
data DiffEntry = DiffEntry
  { dePage    :: !Int
  , deSrcP    :: !Int
  , deSrcQ    :: !Int
  , deTgtP    :: !Int
  , deTgtQ    :: !Int
  , deSrcMod  :: !Integer
  , deTgtMods :: ![Integer]
  , deImage   :: ![Integer]  -- ^ Coefficients in E_r^{p-r, q+r-1}
  , deWitness :: !ZigZagWitness
  } deriving (Show)

data ZigZagWitness = ZigZagWitness
  { zzPage :: !Int
  , zzP    :: !Int
  , zzQ    :: !Int
  , zzX    :: ![Integer]  -- ^ Full-length projection gr_p(z)
  , zzY    :: ![Integer]  -- ^ Full-length projection gr_{p-r}(d z)
  , zzZ    :: ![Integer]  -- ^ Full-length chain z in F_p
  } deriving (Show)

data SpectralReport = SpectralReport
  { srName    :: !String
  , srMaxPage :: !Int
  , srPages   :: ![(Int, [((Int, Int), PageGroup)], [DiffEntry])]
  , srTotalH  :: ![(Int, String)]
  } deriving (Show)

reduceMod :: Integer -> Integer -> Integer
reduceMod 0 x = x
reduceMod m x = x `mod` m

-- | Full exact spectral sequence computation from page 1 up to `maxPage`.
computeSpectralSequence :: FilteredCx -> Int -> SpectralReport
computeSpectralSequence fc maxPage =
  let nGens = length (fcGens fc)
      dMap  = M.fromListWith (+) [ ((i, j), c) | (i, j, c) <- fcDiff fc, c /= 0 ]
      ps    = nub (sort (map fgP (fcGens fc)))
      qs    = nub (sort (map fgQ (fcGens fc)))
      minP  = if null ps then 0 else head ps
      maxP  = if null ps then 0 else last ps
      minQ  = if null qs then 0 else head qs
      maxQ  = if null qs then 0 else last qs
      allId = [0 .. nGens - 1]

      projFullGr pFilt vec =
        [ if fgP (fcGens fc !! i) == pFilt then vec !! i else 0 | i <- allId ]

      runPage r =
        let groupsMap = M.fromList
              [ ((p, q), snd (computePageGroup fc dMap p q r))
              | p <- [minP .. maxP]
              , q <- [minQ .. maxQ]
              , p + q <= fcMaxDeg fc
              ]
            nonTriv = [ (pq, pg) | (pq, pg) <- M.toList groupsMap, not (null (pgModuli pg)) ]
            diffs =
              [ DiffEntry r p q tgtP tgtQ srcMod (pgModuli tgtPg) imgCoords witness
              | ((p, q), srcPg) <- nonTriv
              , let tgtP = p - r
                    tgtQ = q + r - 1
              , tgtP >= minP
              , Just tgtPg <- [M.lookup (tgtP, tgtQ) groupsMap]
              , not (null (pgModuli tgtPg))
              , (srcMod, repAmb) <- zip (pgModuli srcPg) (pgRepAmb srcPg)
              , let dzAmbTgt  = applySubDiff dMap (pgAmbIds srcPg) (pgAmbIds tgtPg) repAmb
                    rawCoords = matVec (pgProjRows tgtPg) dzAmbTgt
                    imgCoords = zipWith reduceMod (pgModuli tgtPg) rawCoords
              , any (/= 0) imgCoords
              , let fullZ  = embedVec (pgAmbIds srcPg) allId repAmb
                    fullDZ = applySubDiff dMap (pgAmbIds srcPg) allId repAmb
                    fullX  = projFullGr p fullZ
                    fullY  = projFullGr tgtP fullDZ
                    witness = ZigZagWitness r p q fullX fullY fullZ
              ]
        in (r, nonTriv, diffs)

      pages = [ runPage r | r <- [1 .. maxPage] ]

      -- Also compute exact total homology H_n(C) for cross-check against E_infty
      totH =
        [ (n, showHomology res)
        | n <- [0 .. fcMaxDeg fc]
        , let bPrev = [ i | (i, g) <- zip [0..] (fcGens fc), fgP g + fgQ g == n - 1 ]
              bCurr = [ i | (i, g) <- zip [0..] (fcGens fc), fgP g + fgQ g == n ]
              bNext = [ i | (i, g) <- zip [0..] (fcGens fc), fgP g + fgQ g == n + 1 ]
              mOut  = subDiffMatrix dMap bPrev bCurr
              mIn   = subDiffMatrix dMap bCurr bNext
              (res, _, _) = homologyWithCert n (length bPrev) (length bCurr) (length bNext) mOut mIn
        ]
  in SpectralReport (fcName fc) maxPage pages totH

-- ---------------------------------------------------------------------------
-- 4. Pure Lean 4 ZigZagCert certificate exporter
-- ---------------------------------------------------------------------------

renderFilteredSpectralLean :: String -> FilteredCx -> [ZigZagWitness] -> String
renderFilteredSpectralLean declPrefix fc witnesses = unlines $
  [ "/- Certificat auto-genere par SSM.Spectral (" ++ fcName fc ++ ") -/"
  , "def " ++ declPrefix ++ "_complex : FiniteFilteredComplex :="
  , "  { gens := [" ++ intercalate ", " [ "⟨" ++ show (fgP g) ++ ", " ++ show (fgQ g) ++ "⟩" | g <- fcGens fc ] ++ "]"
  , "    diff := [" ++ intercalate ", " [ "(" ++ show i ++ ", " ++ show j ++ ", " ++ show c ++ ")" | (i, j, c) <- fcDiff fc, c /= 0 ] ++ "] }"
  , ""
  ] ++ concatMap renderW (zip [1 :: Int ..] witnesses)
  where
    renderW (k, w) =
      let wName = declPrefix ++ "_d" ++ show (zzPage w) ++ "_" ++ show k
      in [ "def " ++ wName ++ "_cert : ZigZagCert :="
         , "  { page := " ++ show (zzPage w)
         , "    p := " ++ show (zzP w)
         , "    x := " ++ show (zzX w)
         , "    y := " ++ show (zzY w)
         , "    z := " ++ show (zzZ w) ++ " }"
         , ""
         , "theorem cert_" ++ wName ++ " : verifyZigZag " ++ declPrefix ++ "_complex " ++ wName ++ "_cert = true := by"
         , "  decide"
         , ""
         ]
