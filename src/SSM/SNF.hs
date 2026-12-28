{-# LANGUAGE BangPatterns #-}

module SSM.SNF
  ( Matrix
  , OracleStats (..)
  , emptyStats
  , addStats
  , CyclicSummand (..)
  , HomologyResult (..)
  , SNFCertData (..)
  , HomologyCertData (..)
  , isZeroHomology
  , showHomology
  , smithNormalForm
  , smithNormalFormWithCert
  , homologyWithCocycles
  , homologyWithCert
  ) where

import Data.IntMap.Strict (IntMap)
import Data.IntMap.Strict qualified as IM
import Data.List (intercalate, sortBy)
import Data.Ord (comparing)

-- | Dense integer matrix represented as rows (0-indexed).
type Matrix = [[Integer]]

data OracleStats = OracleStats
  { snfCalls :: !Int
  , elemOps  :: !Int
  } deriving (Eq, Show)

emptyStats :: OracleStats
emptyStats = OracleStats 0 0

addStats :: OracleStats -> OracleStats -> OracleStats
addStats (OracleStats a b) (OracleStats c d) = OracleStats (a + c) (b + d)

data CyclicSummand = CyclicSummand
  { summandModulus  :: !Int       -- ^ 0 for Z, d >= 2 for Z/dZ
  , summandCocycle  :: ![Int]     -- ^ Fundamental cocycle on C_m basis
  , summandCycleRep :: ![Int]     -- ^ Cycle representative in C_m
  } deriving (Eq, Show)

newtype HomologyResult = HomologyResult
  { homSummands :: [CyclicSummand]
  } deriving (Eq, Show)

data SNFCertData = SNFCertData
  { certRows :: !Int
  , certCols :: !Int
  , certMat  :: !Matrix
  , certU    :: !Matrix
  , certUInv :: !Matrix
  , certD    :: !Matrix
  , certV    :: !Matrix
  , certVInv :: !Matrix
  , certDiag :: ![Integer]
  } deriving (Eq, Show)

data HomologyCertData = HomologyCertData
  { hcDegree        :: !Int
  , hcDimPrev       :: !Int
  , hcDimCurr       :: !Int
  , hcDimNext       :: !Int
  , hcMOut          :: !Matrix
  , hcMIn           :: !Matrix
  , hcSnfOut        :: !SNFCertData
  , hcDimZ          :: !Int
  , hcKerProj       :: !Matrix
  , hcBMat          :: !Matrix
  , hcSnfIn         :: !SNFCertData
  , hcExpectedGroup :: ![Integer]   -- ^ Torsion (>1) then 0 for each Z factor
  } deriving (Eq, Show)

isZeroHomology :: HomologyResult -> Bool
isZeroHomology (HomologyResult xs) = null xs

showHomology :: HomologyResult -> String
showHomology (HomologyResult []) = "0"
showHomology (HomologyResult xs) =
  intercalate " + " (map fmt xs)
  where
    fmt s
      | summandModulus s == 0 = "Z"
      | otherwise             = "Z/" ++ show (summandModulus s)

-- ---------------------------------------------------------------------------
-- Internal indexed matrix helpers using IntMap for clean O(log n) updates
-- ---------------------------------------------------------------------------

type IMat = IntMap (IntMap Integer)

fromDense :: Matrix -> IMat
fromDense rows =
  IM.fromList [ (i, IM.fromList (zip [0..] r)) | (i, r) <- zip [0..] rows ]

toDense :: Int -> Int -> IMat -> Matrix
toDense m n mat =
  [ [ getAt mat i j | j <- [0 .. n - 1] ] | i <- [0 .. m - 1] ]

identityIMat :: Int -> IMat
identityIMat n =
  IM.fromList [ (i, IM.fromList [ (j, if i == j then 1 else 0) | j <- [0 .. n - 1] ])
              | i <- [0 .. n - 1] ]

identityDense :: Int -> Matrix
identityDense n =
  [ [ if i == j then 1 else 0 | j <- [0 .. n - 1] ] | i <- [0 .. n - 1] ]

zeroDense :: Int -> Int -> Matrix
zeroDense m n = replicate m (replicate n 0)

getAt :: IMat -> Int -> Int -> Integer
getAt mat i j = IM.findWithDefault 0 j (IM.findWithDefault IM.empty i mat)

swapRows :: Int -> Int -> IMat -> IMat
swapRows r1 r2 mat
  | r1 == r2  = mat
  | otherwise =
      let row1 = mat IM.! r1
          row2 = mat IM.! r2
      in IM.insert r1 row2 (IM.insert r2 row1 mat)

swapCols :: Int -> Int -> IMat -> IMat
swapCols c1 c2 mat
  | c1 == c2  = mat
  | otherwise = IM.map swapInRow mat
  where
    swapInRow row =
      let v1 = IM.findWithDefault 0 c1 row
          v2 = IM.findWithDefault 0 c2 row
      in IM.insert c1 v2 (IM.insert c2 v1 row)

negateRow :: Int -> IMat -> IMat
negateRow r = IM.adjust (IM.map negate) r

negateCol :: Int -> IMat -> IMat
negateCol c = IM.map (IM.adjust negate c)

addRow :: Int -> Int -> Integer -> IMat -> IMat
addRow dst src q mat
  | q == 0    = mat
  | otherwise =
      let srow = mat IM.! src
      in IM.adjust (IM.unionWith (\s d -> d + q * s) srow) dst mat

addCol :: Int -> Int -> Integer -> IMat -> IMat
addCol dst src q mat
  | q == 0    = mat
  | otherwise = IM.map upd mat
  where
    upd row =
      let s = IM.findWithDefault 0 src row
          d = IM.findWithDefault 0 dst row
      in IM.insert dst (d + q * s) row

-- | Smith Normal Form with full unimodular inverse certificates (U, U^-1, D, V, V^-1).
smithNormalFormWithCert :: Int -> Int -> Matrix -> (SNFCertData, OracleStats)
smithNormalFormWithCert m n mat0 =
  let d0    = fromDense mat0
      u0    = identityIMat m
      uinv0 = identityIMat m
      v0    = identityIMat n
      vinv0 = identityIMat n
      (uF, uinvF, dF, vF, vinvF, ops) = go 0 u0 uinv0 d0 v0 vinv0 0
      dDense = toDense m n dF
      diag   = [ (dDense !! i) !! i | i <- [0 .. min m n - 1], (dDense !! i) !! i /= 0 ]
      cert   = SNFCertData
        { certRows = m
        , certCols = n
        , certMat  = mat0
        , certU    = toDense m m uF
        , certUInv = toDense m m uinvF
        , certD    = dDense
        , certV    = toDense n n vF
        , certVInv = toDense n n vinvF
        , certDiag = diag
        }
  in (cert, OracleStats 1 ops)
  where
    lim = min m n

    go !k u uinv d v vinv !ops
      | k >= lim  = (u, uinv, d, v, vinv, ops)
      | otherwise =
          case findMinNonZero k d of
            Nothing -> (u, uinv, d, v, vinv, ops)
            Just (pr, pc) ->
              let (u1, ui1, d1, ops1) =
                    if pr /= k
                    then (swapRows k pr u, swapCols k pr uinv, swapRows k pr d, ops + 1)
                    else (u, uinv, d, ops)
                  (d2, v2, vinv2, ops2) =
                    if pc /= k
                    then (swapCols k pc d1, swapCols k pc v, swapRows k pc vinv, ops1 + 1)
                    else (d1, v, vinv, ops1)
                  (u3, ui3, d3, v3, vinv3, ops3) = eliminate k u1 ui1 d2 v2 vinv2 ops2
              in go (k + 1) u3 ui3 d3 v3 vinv3 ops3

    findMinNonZero k d =
      let candidates =
            [ (abs val, i, j)
            | i <- [k .. m - 1]
            , j <- [k .. n - 1]
            , let val = getAt d i j
            , val /= 0
            ]
      in case candidates of
           [] -> Nothing
           cs -> let (_, i, j) = minimum cs in Just (i, j)

    eliminate k u uinv d v vinv !ops =
      let (u1, ui1, d1, ops1) =
            if getAt d k k < 0
            then (negateRow k u, negateCol k uinv, negateRow k d, ops + 1)
            else (u, uinv, d, ops)
          (u2, ui2, d2, ops2, chR) = elimRows k u1 ui1 d1 ops1
          (d3, v3, vinv3, ops3, chC) = elimCols k d2 v vinv ops2
      in if chR || chC
         then
           case findMinInRowCol k d3 of
             Just (pr, pc) ->
               let (u4, ui4, d4, ops4) =
                     if pr /= k then (swapRows k pr u2, swapCols k pr ui2, swapRows k pr d3, ops3 + 1) else (u2, ui2, d3, ops3)
                   (d5, v5, vinv5, ops5) =
                     if pc /= k then (swapCols k pc d4, swapCols k pc v3, swapRows k pc vinv3, ops4 + 1) else (d4, v3, vinv3, ops4)
               in eliminate k u4 ui4 d5 v5 vinv5 ops5
             Nothing -> eliminate k u2 ui2 d3 v3 vinv3 ops3
         else
           let piv = getAt d3 k k
           in case findNonMultiple k piv d3 of
                Nothing -> (u2, ui2, d3, v3, vinv3, ops3)
                Just (bi, _) ->
                  let u4  = addRow k bi 1 u2
                      ui4 = addCol bi k (-1) ui2
                      d4  = addRow k bi 1 d3
                  in eliminate k u4 ui4 d4 v3 vinv3 (ops3 + 1)

    elimRows k u uinv d !ops =
      let piv = getAt d k k
          step (uA, uiA, dA, oA, ch) i =
            let val = getAt dA i k
            in if val == 0
               then (uA, uiA, dA, oA, ch)
               else
                 let q   = val `quot` piv
                     uB  = addRow i k (-q) uA
                     uiB = addCol k i q uiA
                     dB  = addRow i k (-q) dA
                 in (uB, uiB, dB, oA + 1, True)
      in foldl step (u, uinv, d, ops, False) [k + 1 .. m - 1]

    elimCols k d v vinv !ops =
      let piv = getAt d k k
          step (dA, vA, viA, oA, ch) j =
            let val = getAt dA k j
            in if val == 0
               then (dA, vA, viA, oA, ch)
               else
                 let q   = val `quot` piv
                     dB  = addCol j k (-q) dA
                     vB  = addCol j k (-q) vA
                     viB = addRow k j q viA
                 in (dB, vB, viB, oA + 1, True)
      in foldl step (d, v, vinv, ops, False) [k + 1 .. n - 1]

    findMinInRowCol k d =
      let piv = abs (getAt d k k)
          cs  = [ (abs v, i, k) | i <- [k + 1 .. m - 1], let v = getAt d i k, v /= 0 ]
             ++ [ (abs v, k, j) | j <- [k + 1 .. n - 1], let v = getAt d k j, v /= 0 ]
      in case filter (\(a, _, _) -> a < piv) cs of
           [] -> Nothing
           xs -> let (_, i, j) = minimum xs in Just (i, j)

    findNonMultiple k piv d =
      case [ (i, j)
           | i <- [k + 1 .. m - 1]
           , j <- [k + 1 .. n - 1]
           , getAt d i j `rem` piv /= 0
           ] of
        []    -> Nothing
        (x:_) -> Just x

-- | Backwards-compatible SNF returning (U, D, V, V_inv, stats).
smithNormalForm :: Int -> Int -> Matrix -> (Matrix, Matrix, Matrix, Matrix, OracleStats)
smithNormalForm m n mat0 =
  let (c, st) = smithNormalFormWithCert m n mat0
  in (certU c, certD c, certV c, certVInv c, st)

-- ---------------------------------------------------------------------------
-- Dense matrix multiplication and Homology + Fundamental Cocycle + Lean Cert
-- ---------------------------------------------------------------------------

matMul :: Matrix -> Matrix -> Matrix
matMul a b
  | null a || null b = []
  | otherwise =
      let bt = transposeMat b
      in [ [ sum (zipWith (*) row col) | col <- bt ] | row <- a ]

transposeMat :: Matrix -> Matrix
transposeMat []     = []
transposeMat ([]:_) = []
transposeMat rows   = map head rows : transposeMat (map tail rows)

trivialZeroSNFCert :: Int -> Int -> SNFCertData
trivialZeroSNFCert r c = SNFCertData
  { certRows = r
  , certCols = c
  , certMat  = zeroDense r c
  , certU    = identityDense r
  , certUInv = identityDense r
  , certD    = zeroDense r c
  , certV    = identityDense c
  , certVInv = identityDense c
  , certDiag = []
  }

-- | Compute H_k = ker(d_k) / im(d_{k+1}), fundamental cocycles, AND full SNF Lean certificate.
homologyWithCert
  :: Int             -- ^ degree k
  -> Int             -- ^ dim C_{k-1}
  -> Int             -- ^ dim C_k
  -> Int             -- ^ dim C_{k+1}
  -> Matrix          -- ^ d_k : C_k -> C_{k-1} (dimPrev x dimCurr)
  -> Matrix          -- ^ d_{k+1} : C_{k+1} -> C_k (dimCurr x dimNext)
  -> (HomologyResult, HomologyCertData, OracleStats)
homologyWithCert deg dimPrev dimCurr dimNext mOut mIn =
  let (snfOut, st1) =
        if dimPrev == 0 || dimCurr == 0 || all (all (== 0)) mOut
        then (trivialZeroSNFCert dimPrev dimCurr, emptyStats)
        else smithNormalFormWithCert dimPrev dimCurr mOut
      rankOut = length (certDiag snfOut)
      dimZ    = dimCurr - rankOut
      kerProj = drop rankOut (certVInv snfOut)
      bMat    = if dimZ == 0 || dimNext == 0
                then zeroDense dimZ dimNext
                else matMul kerProj mIn
      (snfIn, st2) =
        if dimZ == 0 || dimNext == 0 || all (all (== 0)) bMat
        then (trivialZeroSNFCert dimZ dimNext, emptyStats)
        else smithNormalFormWithCert dimZ dimNext bMat
      totStats = addStats st1 st2
      pMat     = if dimZ == 0 || dimCurr == 0 then [] else matMul (certU snfIn) kerProj
      diagIn   = certDiag snfIn
      rawSummands =
        [ CyclicSummand
            { summandModulus  = fromInteger dVal
            , summandCocycle  =
                if dVal == 0
                then map fromInteger (pMat !! i)
                else map (\x -> fromInteger (x `mod` dVal)) (pMat !! i)
            , summandCycleRep = []
            }
        | i <- [0 .. dimZ - 1]
        , let dVal = if i < length diagIn then diagIn !! i else 0
        , dVal /= 1
        ]
      sorted = sortBy (comparing (\s -> (summandModulus s == 0, summandModulus s))) rawSummands
      expectedGrp = filter (> 1) diagIn ++ replicate (dimZ - length diagIn) 0
      cert = HomologyCertData
        { hcDegree        = deg
        , hcDimPrev       = dimPrev
        , hcDimCurr       = dimCurr
        , hcDimNext       = dimNext
        , hcMOut          = mOut
        , hcMIn           = mIn
        , hcSnfOut        = snfOut
        , hcDimZ          = dimZ
        , hcKerProj       = kerProj
        , hcBMat          = bMat
        , hcSnfIn         = snfIn
        , hcExpectedGroup = expectedGrp
        }
  in (HomologyResult sorted, cert, totStats)

-- | Compute H_k = ker(d_k) / im(d_{k+1}) together with fundamental cocycles.
homologyWithCocycles
  :: Int             -- ^ dim C_k
  -> Maybe Matrix    -- ^ d_k : C_k -> C_{k-1} (Nothing if k == 0)
  -> Matrix          -- ^ d_{k+1} : C_{k+1} -> C_k
  -> (HomologyResult, OracleStats)
homologyWithCocycles dimCurr mOut mIn =
  let (dimPrev, mo) = case mOut of
        Nothing -> (0, [])
        Just m  -> (length m, m)
      dimNext = if null mIn then 0 else length (head mIn)
      (res, _, st) = homologyWithCert 0 dimPrev dimCurr dimNext mo mIn
  in (res, st)
