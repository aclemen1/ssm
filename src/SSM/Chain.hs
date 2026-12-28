{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

module SSM.Chain
  ( -- * Coefficient rings: Z (Int) and p-local integers Z_(p) (ZLoc p)
    Coeff (..)
  , ZLoc (..)
  , modInv
    -- * Generators and sparse linear combinations
  , Gmsm (..)
  , AbSm (..)
  , Gen (..)
  , Comb
  , combZero
  , combSingle
  , combAdd
  , combAddScaled
  , combSub
  , combScale
  , applyLinear
    -- * Pure memoization helpers
  , memo1
  , memo2
    -- * Chain complexes and Rubio-Sergeraert reductions
  , ChainComplex (..)
  , mkChainComplex
  , diffComb
  , basisOf
  , boundaryMatrix
  , homologyOf
  , homologyCertOf
  , verifyD2
  , tensorComplex
  , Reduction (..)
  , mkReduction
  , fComb
  , gComb
  , hComb
  , identityReduction
  , composeReduction
  , tensorReduction
    -- * Basic Perturbation Lemma and discrete Morse reduction
  , bpl
  , morseReduceEffective
  ) where

import Data.IORef
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as M
import Data.Proxy (Proxy (..))
import Data.Ratio (denominator, numerator)
import GHC.TypeLits (KnownNat, Nat, natVal)
import SSM.SNF
import System.IO.Unsafe (unsafePerformIO)

-- ---------------------------------------------------------------------------
-- 0. Coefficient rings: Z (Int) and Z_(p) (ZLoc p)
-- ---------------------------------------------------------------------------

-- | Extended Euclidean modular inverse of a modulo m (requires gcd(a, m) == 1).
modInv :: Integer -> Integer -> Integer
modInv a m =
  let (g, x, _) = egcd (a `mod` m) m
  in if g /= 1
     then error ("modInv: " ++ show a ++ " is not invertible mod " ++ show m)
     else x `mod` m
  where
    egcd 0 b = (b, 0, 1)
    egcd x y =
      let (g, s, t) = egcd (y `mod` x) x
      in (g, t - (y `div` x) * s, s)

-- | Abstract coefficient ring supporting exact homology and Morse contractions.
class (Eq r, Num r, Show r) => Coeff r where
  isZeroC         :: r -> Bool
  isUnitC         :: r -> Bool         -- ^ +-1 for Z; gcd(num, p) == 1 for Z_(p)
  invUnitC        :: r -> r            -- ^ inverse of a unit in r
  fromIntC        :: Int -> r
  isSimpleUnitC   :: r -> Bool         -- ^ prefer +-1 pivots to keep fractions tiny
  denomC          :: r -> Integer      -- ^ denominator in Z_(p) (1 for Int)
  scaleIntegerC   :: Integer -> r -> r -- ^ exact scaling by an integer
  isExactIntC     :: Proxy r -> Bool   -- ^ True for Int (denominators always 1)
  toModPk         :: Int -> r -> Int   -- ^ projection to Z/pkZ (or Z when pk == 0)
  toIntegerScaled :: [[r]] -> Matrix   -- ^ clear p'-denominators -> exact integer matrix

instance Coeff Int where
  {-# INLINE isZeroC #-}
  isZeroC = (== 0)
  {-# INLINE isUnitC #-}
  isUnitC c = c == 1 || c == -1
  {-# INLINE invUnitC #-}
  invUnitC c = c
  {-# INLINE fromIntC #-}
  fromIntC = id
  {-# INLINE isSimpleUnitC #-}
  isSimpleUnitC c = c == 1 || c == -1
  {-# INLINE denomC #-}
  denomC _ = 1
  {-# INLINE scaleIntegerC #-}
  scaleIntegerC k c = fromInteger k * c
  {-# INLINE isExactIntC #-}
  isExactIntC _ = True
  {-# INLINE toModPk #-}
  toModPk 0 c  = c
  toModPk pk c = c `mod` pk
  toIntegerScaled = map (map fromIntegral)

-- | Ring of p-local integers Z_(p) = { a/b in Q : p does not divide b }.
newtype ZLoc (p :: Nat) = ZLoc { unZLoc :: Rational }
  deriving (Eq, Ord, Num, Fractional, Show)

instance KnownNat p => Coeff (ZLoc p) where
  {-# INLINE isZeroC #-}
  isZeroC (ZLoc r) = r == 0
  {-# INLINE isUnitC #-}
  isUnitC (ZLoc r) =
    let pv = natVal (Proxy @p)
    in r /= 0 && numerator r `mod` pv /= 0 && denominator r `mod` pv /= 0
  {-# INLINE invUnitC #-}
  invUnitC (ZLoc r) = ZLoc (recip r)
  {-# INLINE fromIntC #-}
  fromIntC = ZLoc . fromIntegral
  {-# INLINE isSimpleUnitC #-}
  isSimpleUnitC (ZLoc r) = r == 1 || r == -1
  {-# INLINE denomC #-}
  denomC (ZLoc r) = denominator r
  {-# INLINE scaleIntegerC #-}
  scaleIntegerC k (ZLoc r) = ZLoc (fromInteger k * r)
  {-# INLINE isExactIntC #-}
  isExactIntC _ = False
  toModPk 0 (ZLoc r)
    | denominator r == 1 = fromInteger (numerator r)
    | otherwise          = error ("ZLoc.toModPk 0: non-integer coefficient " ++ show r)
  toModPk pk (ZLoc r) =
    let a    = numerator r
        b    = denominator r
        pkI  = fromIntegral pk
        invB = modInv b pkI
    in fromInteger ((a * invB) `mod` pkI)
  toIntegerScaled mat =
    let denoms = [ denominator r | row <- mat, ZLoc r <- row, r /= 0 ]
        lcmD   = foldl' lcm 1 denoms
    in [ [ numerator (r * fromInteger lcmD) | ZLoc r <- row ] | row <- mat ]

-- ---------------------------------------------------------------------------
-- 1. Pure memoization (local IORef per call, zero global sharing)
-- ---------------------------------------------------------------------------

{-# NOINLINE memo1 #-}
memo1 :: Ord a => (a -> b) -> (a -> b)
memo1 fn = unsafePerformIO $ do
  ref <- newIORef M.empty
  pure $ \ !x -> unsafePerformIO $ do
    mp <- readIORef ref
    case M.lookup x mp of
      Just v  -> pure v
      Nothing -> do
        let !v = fn x
        modifyIORef' ref (M.insert x v)
        pure v

{-# NOINLINE memo2 #-}
memo2 :: (Ord a, Ord b) => (a -> b -> c) -> (a -> b -> c)
memo2 fn = unsafePerformIO $ do
  ref <- newIORef M.empty
  pure $ \ !x !y -> unsafePerformIO $ do
    mp <- readIORef ref
    let !k = (x, y)
    case M.lookup k mp of
      Just v  -> pure v
      Nothing -> do
        let !v = fn x y
        modifyIORef' ref (M.insert k v)
        pure v

-- ---------------------------------------------------------------------------
-- 2. Algebraic data types for simplices and chain generators
-- ---------------------------------------------------------------------------

data Gmsm
  = GBase !Int           -- ^ Basepoint (0) or sphere/Moore cell
  | GBar ![Int]          -- ^ Non-degenerate tuple in K(G, 1) = W-bar(G)
  | GWBar ![AbSm]        -- ^ Non-degenerate tuple in W-bar(A)
  | GCrPr !AbSm !AbSm    -- ^ Non-degenerate pair in X x Y or B x_tau F
  | GWedgeL !Gmsm        -- ^ Non-basepoint simplex in left summand of X v Y
  | GWedgeR !Gmsm        -- ^ Non-basepoint simplex in right summand of X v Y
  | GSusp !Gmsm          -- ^ Suspended simplex sigma(x) in Sigma X = CX / X
  deriving (Eq, Ord, Show)

data AbSm = AbSm
  { abDgop :: !Int
  , abGmsm :: !Gmsm
  } deriving (Eq, Ord, Show)

data Gen
  = GSimplex !Gmsm
  | GEm !Int             -- ^ 0 = "1"/"a0", 1 = "e1"/"a1", q = "a_q"
  | GTensor !Int !Gen !Gen
  | GBarGen ![(Int, Gen)]
  deriving (Eq, Ord, Show)

type Comb r = Map Gen r

combZero :: Comb r
combZero = M.empty

{-# INLINABLE combSingle #-}
combSingle :: Coeff r => Gen -> r -> Comb r
combSingle g c
  | isZeroC c = M.empty
  | otherwise = M.singleton g c

{-# INLINABLE combAddScaled #-}
combAddScaled :: Coeff r => Comb r -> r -> Comb r -> Comb r
combAddScaled target s src
  | isZeroC s || M.null src = target
  | M.null target           = combScale s src
  | otherwise               = M.foldlWithKey' step target src
  where
    step acc k v =
      let !delta = s * v
      in M.alter (upd delta) k acc
    upd !d Nothing  = if isZeroC d then Nothing else Just d
    upd !d (Just a) = let !res = a + d in if isZeroC res then Nothing else Just res

{-# INLINABLE combAdd #-}
combAdd :: Coeff r => Comb r -> Comb r -> Comb r
combAdd a b = combAddScaled a 1 b

{-# INLINABLE combSub #-}
combSub :: Coeff r => Comb r -> Comb r -> Comb r
combSub a b = combAddScaled a (-1) b

{-# INLINABLE combScale #-}
combScale :: Coeff r => r -> Comb r -> Comb r
combScale s c
  | isZeroC s = M.empty
  | s == 1    = c
  | otherwise = M.map (* s) c

{-# INLINABLE applyLinear #-}
applyLinear :: Coeff r => (Int -> Gen -> Comb r) -> Int -> Comb r -> Comb r
applyLinear fn deg c
  | M.null c  = M.empty
  | otherwise = M.foldlWithKey' (\acc g coeff -> combAddScaled acc coeff (fn deg g)) M.empty c

-- ---------------------------------------------------------------------------
-- 3. Chain complexes over Coeff r
-- ---------------------------------------------------------------------------

data ChainComplex r = ChainComplex
  { cxName  :: !String
  , cxDiff  :: !(Int -> Gen -> Comb r)
  , cxBasis :: !(Maybe (Int -> [Gen]))
  }

mkChainComplex :: String -> (Int -> Gen -> Comb r) -> Maybe (Int -> [Gen]) -> ChainComplex r
mkChainComplex name rawDiff rawBasis =
  let diffMemo  = memo2 $ \deg g -> if deg <= 0 then M.empty else rawDiff deg g
      basisMemo = fmap memo1 rawBasis
  in ChainComplex name diffMemo basisMemo

{-# INLINABLE diffComb #-}
diffComb :: Coeff r => ChainComplex r -> Int -> Comb r -> Comb r
diffComb cx deg c
  | deg <= 0 || M.null c = M.empty
  | otherwise            = applyLinear (cxDiff cx) deg c

basisOf :: ChainComplex r -> Int -> [Gen]
basisOf cx deg
  | deg < 0   = []
  | otherwise = case cxBasis cx of
      Just bf -> bf deg
      Nothing -> error ("ChainComplex " ++ cxName cx ++ " is not effective")

boundaryMatrix :: Coeff r => ChainComplex r -> Int -> Matrix
boundaryMatrix cx deg =
  let cols   = basisOf cx deg
      rows   = basisOf cx (deg - 1)
      rowIdx = M.fromList (zip rows [0 :: Int ..])
      nRows  = length rows
      colMaps =
        [ M.foldlWithKey'
            (\acc g coeff -> M.insertWith (+) (rowIdx M.! g) coeff acc)
            M.empty
            (cxDiff cx deg gCol)
        | gCol <- cols
        ]
      rawMat = [ [ M.findWithDefault 0 i cm | cm <- colMaps ] | i <- [0 .. nRows - 1] ]
  in toIntegerScaled rawMat

homologyOf :: Coeff r => ChainComplex r -> Int -> (HomologyResult, OracleStats)
homologyOf cx deg =
  let (res, _, st) = homologyCertOf cx deg
  in (res, st)

homologyCertOf :: Coeff r => ChainComplex r -> Int -> (HomologyResult, HomologyCertData, OracleStats)
homologyCertOf cx deg =
  let dimPrev = if deg >= 1 then length (basisOf cx (deg - 1)) else 0
      dimCurr = length (basisOf cx deg)
      dimNext = length (basisOf cx (deg + 1))
      mOut    = if deg >= 1 then boundaryMatrix cx deg else []
      mIn     = boundaryMatrix cx (deg + 1)
  in homologyWithCert deg dimPrev dimCurr dimNext mOut mIn

verifyD2 :: Coeff r => ChainComplex r -> Int -> ()
verifyD2 cx maxDeg =
  let bad =
        [ (q, g, dd)
        | q <- [2 .. maxDeg]
        , g <- basisOf cx q
        , let dd = diffComb cx (q - 1) (cxDiff cx q g)
        , not (M.null dd)
        ]
  in case bad of
       []           -> ()
       ((q, g, d):_) -> error ("[" ++ cxName cx ++ "] d^2 /= 0 at deg " ++ show q ++ " on " ++ show g ++ ": " ++ show d)

{-# INLINABLE tensorComplex #-}
tensorComplex :: Coeff r => ChainComplex r -> ChainComplex r -> ChainComplex r
tensorComplex a b = mkChainComplex ("(" ++ cxName a ++ " x " ++ cxName b ++ ")") diffFn basisFn
  where
    diffFn deg (GTensor da ga gb) =
      let db   = deg - da
          t1   = if da >= 1
                 then M.foldlWithKey'
                        (\acc a2 c -> combAddScaled acc c (M.singleton (GTensor (da - 1) a2 gb) 1))
                        M.empty (cxDiff a da ga)
                 else M.empty
          sign = if odd da then (-1) else 1
          t2   = if db >= 1
                 then M.foldlWithKey'
                        (\acc b2 c -> combAddScaled acc (sign * c) (M.singleton (GTensor da ga b2) 1))
                        t1 (cxDiff b db gb)
                 else t1
      in t2
    diffFn _ g = error ("tensorComplex: expected GTensor, got " ++ show g)

    basisFn = case (cxBasis a, cxBasis b) of
      (Just ba, Just bb) -> Just $ \deg ->
        [ GTensor da ga gb
        | da <- [0 .. deg]
        , let db = deg - da
        , ga <- ba da
        , gb <- bb db
        ]
      _ -> Nothing

-- ---------------------------------------------------------------------------
-- 4. Reductions (f, g, h) : top ==> bot over Coeff r
-- ---------------------------------------------------------------------------

data Reduction r = Reduction
  { redTop    :: !(ChainComplex r)
  , redBot    :: !(ChainComplex r)
  , redF      :: !(Int -> Gen -> Comb r)
  , redG      :: !(Int -> Gen -> Comb r)
  , redH      :: !(Int -> Gen -> Comb r)
  , redFDenom :: !(Int -> Integer)
  , redGDenom :: !(Int -> Integer)
  , redHDenom :: !(Int -> Integer)
  }

mkReduction
  :: ChainComplex r
  -> ChainComplex r
  -> (Int -> Gen -> Comb r)
  -> (Int -> Gen -> Comb r)
  -> (Int -> Gen -> Comb r)
  -> Reduction r
mkReduction top bot f g h =
  Reduction top bot (memo2 f) (memo2 g) (memo2 h) (const 1) (const 1) (const 1)

{-# INLINABLE fComb #-}
{-# INLINABLE gComb #-}
{-# INLINABLE hComb #-}
fComb, gComb, hComb :: Coeff r => Reduction r -> Int -> Comb r -> Comb r
fComb r = applyLinear (redF r)
gComb r = applyLinear (redG r)
hComb r = applyLinear (redH r)

identityReduction :: Coeff r => ChainComplex r -> Reduction r
identityReduction cx =
  Reduction cx cx (\_ x -> M.singleton x 1) (\_ y -> M.singleton y 1) (\_ _ -> M.empty)
    (const 1) (const 1) (const 1)

{-# INLINABLE composeReduction #-}
composeReduction :: Coeff r => Reduction r -> Reduction r -> Reduction r
composeReduction r1 r2 =
  (mkReduction (redTop r1) (redBot r2) fFn gFn hFn)
    { redFDenom = memo1 $ \q -> redFDenom r1 q * redFDenom r2 q
    , redGDenom = memo1 $ \q -> redGDenom r1 q * redGDenom r2 q
    , redHDenom = memo1 $ \q -> lcm (redHDenom r1 q) (redGDenom r1 (q + 1) * redHDenom r2 q * redFDenom r1 q)
    }
  where
    fFn q x = fComb r2 q (redF r1 q x)
    gFn q z = gComb r1 q (redG r2 q z)
    hFn q x = combAdd (redH r1 q x) (gComb r1 (q + 1) (hComb r2 q (redF r1 q x)))

{-# INLINABLE tensorReduction #-}
tensorReduction :: Coeff r => Reduction r -> Reduction r -> Reduction r
tensorReduction r1 r2 =
  (mkReduction top bot fFn gFn hFn)
    { redFDenom = memo1 $ \q -> foldl' lcm 1 [ redFDenom r1 da * redFDenom r2 (q - da) | da <- [0 .. q] ]
    , redGDenom = memo1 $ \q -> foldl' lcm 1 [ redGDenom r1 da * redGDenom r2 (q - da) | da <- [0 .. q] ]
    , redHDenom = memo1 $ \q ->
        foldl' lcm 1
          [ lcm (redHDenom r1 da) (redGDenom r1 da * redFDenom r1 da * redHDenom r2 (q - da))
          | da <- [0 .. q]
          ]
    }
  where
    top = tensorComplex (redTop r1) (redTop r2)
    bot = tensorComplex (redBot r1) (redBot r2)

    fFn deg (GTensor da a b) =
      let fa = redF r1 da a
          fb = redF r2 (deg - da) b
      in if M.null fa || M.null fb
         then M.empty
         else M.foldlWithKey'
                (\acc a2 ca -> M.foldlWithKey'
                   (\acc2 b2 cb -> combAddScaled acc2 (ca * cb) (M.singleton (GTensor da a2 b2) 1))
                   acc fb)
                M.empty fa
    fFn _ g = error ("tensorReduction.f: " ++ show g)

    gFn deg (GTensor da a b) =
      let ga = redG r1 da a
          gb = redG r2 (deg - da) b
      in if M.null ga || M.null gb
         then M.empty
         else M.foldlWithKey'
                (\acc a2 ca -> M.foldlWithKey'
                   (\acc2 b2 cb -> combAddScaled acc2 (ca * cb) (M.singleton (GTensor da a2 b2) 1))
                   acc gb)
                M.empty ga
    gFn _ g = error ("tensorReduction.g: " ++ show g)

    hFn deg (GTensor da a b) =
      let db = deg - da
          ha = redH r1 da a
          t1 = M.foldlWithKey'
                 (\acc a2 ca -> combAddScaled acc ca (M.singleton (GTensor (da + 1) a2 b) 1))
                 M.empty ha
          hb = redH r2 db b
      in if M.null hb
         then t1
         else
           let gfa  = gComb r1 da (redF r1 da a)
               sign = if odd da then (-1) else 1
           in if M.null gfa
              then t1
              else M.foldlWithKey'
                     (\acc a2 ca -> M.foldlWithKey'
                        (\acc2 b2 cb -> combAddScaled acc2 (sign * ca * cb) (M.singleton (GTensor da a2 b2) 1))
                        acc hb)
                     t1 gfa
    hFn _ g = error ("tensorReduction.h: " ++ show g)

-- ---------------------------------------------------------------------------
-- 5. Basic Perturbation Lemma (Brown 1967, Lean-verified in Reduction.lean)
-- ---------------------------------------------------------------------------

{-# INLINABLE bpl #-}
bpl :: forall r. Coeff r => Reduction r -> (Int -> Gen -> Comb r) -> Maybe (ChainComplex r) -> Reduction r
bpl red deltaTop mNewTop =
  (mkReduction newTop newBot fPert gPert hPert)
    { redFDenom = memo1 $ \q ->
        let hMax = foldl' lcm 1 [ redHDenom red k | k <- [0 .. q] ]
        in if hMax == 1 then redFDenom red q else redFDenom red q * (hMax ^ (q + 1))
    , redGDenom = memo1 $ \q ->
        let hMax = foldl' lcm 1 [ redHDenom red k | k <- [0 .. q] ]
        in if hMax == 1 then redGDenom red q else redGDenom red q * (hMax ^ (q + 1))
    , redHDenom = memo1 $ \q ->
        let hMax = foldl' lcm 1 [ redHDenom red k | k <- [0 .. q] ]
        in if hMax == 1 then 1 else hMax ^ (q + 2)
    }
  where
    newTop = case mNewTop of
      Just t  -> t
      Nothing -> mkChainComplex
        ("Pert(" ++ cxName (redTop red) ++ ")")
        (\q x -> combAdd (cxDiff (redTop red) q x) (deltaTop q x))
        (cxBasis (redTop red))

    deltaComb deg c
      | deg <= 0 || M.null c = M.empty
      | otherwise            = applyLinear deltaTop deg c

    phiGen :: Int -> Gen -> Comb r
    phiGen = memo2 $ \deg x ->
      if deg <= 0
      then M.empty
      else
        let loop !steps term !acc
              | M.null term = acc
              | steps > 200 = error "BPL: (delta h) not nilpotent after 200 steps!"
              | otherwise   =
                  let !acc' = combAdd acc term
                      ht    = hComb red (deg - 1) term
                  in if M.null ht
                     then acc'
                     else loop (steps + 1) (combScale (-1) (deltaComb deg ht)) acc'
        in loop (0 :: Int) (deltaTop deg x) M.empty

    phiComb deg c
      | deg <= 0 || M.null c = M.empty
      | otherwise            = applyLinear phiGen deg c

    newBot = mkChainComplex
      ("BPL(" ++ cxName (redBot red) ++ ")")
      (\q y -> combAdd (cxDiff (redBot red) q y) (fComb red (q - 1) (phiComb q (redG red q y))))
      (cxBasis (redBot red))

    fPert q x =
      let hx = redH red q x
      in if M.null hx
         then redF red q x
         else combSub (redF red q x) (fComb red q (phiComb (q + 1) hx))

    gPert q y =
      let gy = redG red q y
      in if M.null gy || q == 0
         then gy
         else
           let phigy = phiComb q gy
           in if M.null phigy then gy else combSub gy (hComb red (q - 1) phigy)

    hPert q x =
      let hx = redH red q x
      in if M.null hx
         then M.empty
         else
           let phihx = phiComb (q + 1) hx
           in if M.null phihx then hx else combSub hx (hComb red q phihx)

-- ---------------------------------------------------------------------------
-- 6. Discrete algebraic Morse reduction over any Coeff r (eliminates all units!)
--    Over Int: eliminates +-1. Over ZLoc p: eliminates EVERY c in Z_(p)^x !
-- ---------------------------------------------------------------------------

{-# INLINABLE morseReduceEffective #-}
morseReduceEffective :: forall r. Coeff r => ChainComplex r -> Int -> Reduction r
morseReduceEffective eff maxDeg =
  let finalRed = foldl' reduceDeg (identityReduction eff) [0 .. maxDeg - 1]
  in if isExactIntC (Proxy @r)
     then finalRed
     else finalRed
            { redFDenom = memo1 $ \q ->
                foldl' lcm 1 [ denomC c | x <- basisOf eff q, (_, c) <- M.toList (redF finalRed q x) ]
            , redGDenom = memo1 $ \q ->
                foldl' lcm 1 [ denomC c | y <- basisOf (redBot finalRed) q, (_, c) <- M.toList (redG finalRed q y) ]
            , redHDenom = memo1 $ \q ->
                foldl' lcm 1 [ denomC c | x <- basisOf eff q, (_, c) <- M.toList (redH finalRed q x) ]
            }
  where
    reduceDeg curRed q =
      let curCx = redBot curRed
          bUp   = basisOf curCx (q + 1)
          bLo   = basisOf curCx q
      in case findBestPivot curCx (q + 1) bUp of
           Nothing -> curRed
           Just (uPiv, vPiv, cPiv, duPiv) ->
             let invC  = invUnitC cPiv
                 rComb = M.delete vPiv duPiv
                 lam   = M.fromList
                           [ (w, lv)
                           | w <- bUp
                           , w /= uPiv
                           , let lv = M.findWithDefault 0 vPiv (cxDiff curCx (q + 1) w)
                           , not (isZeroC lv)
                           ]
                 newLo   = filter (/= vPiv) bLo
                 newUp   = filter (/= uPiv) bUp
                 stepRed = makeStep curCx q uPiv vPiv invC rComb lam newLo newUp
             in reduceDeg (composeReduction curRed stepRed) q

    findBestPivot cx q1 bUp =
      let cands =
            [ ((M.size du, not (isSimpleUnitC c)), u, v, c, du)
            | u <- bUp
            , let du = cxDiff cx q1 u
            , (v, c) <- M.toList du
            , isUnitC c
            ]
      in case cands of
           [] -> Nothing
           _  -> let (_, u, v, c, du) = foldl1 (\a@(sa,_,_,_,_) b@(sb,_,_,_,_) -> if sa <= sb then a else b) cands
                 in Just (u, v, c, du)

    makeStep prev q uPiv vPiv invC rComb lam newLo newUp =
      let fFn deg x
            | deg == q + 1 && x == uPiv = M.empty
            | deg == q     && x == vPiv = combScale (-invC) rComb
            | otherwise                 = M.singleton x 1

          gFn deg y
            | deg == q + 1 = case M.lookup y lam of
                Just lv -> M.fromList [(y, 1), (uPiv, -invC * lv)]
                Nothing -> M.singleton y 1
            | otherwise = M.singleton y 1

          hFn deg x
            | deg == q && x == vPiv = M.singleton uPiv invC
            | otherwise             = M.empty

          diffFn deg y
            | deg == q + 2 = M.delete uPiv (cxDiff prev deg y)
            | deg == q + 1 =
                let dy = cxDiff prev deg y
                in case M.lookup y lam of
                     Nothing -> dy
                     Just lv -> combAddScaled (M.delete vPiv dy) (-invC * lv) rComb
            | otherwise = cxDiff prev deg y

          basisFn deg
            | deg == q     = newLo
            | deg == q + 1 = newUp
            | otherwise    = basisOf prev deg

          smallCx = mkChainComplex ("Morse(" ++ cxName prev ++ ")") diffFn (Just basisFn)
      in mkReduction prev smallCx fFn gFn hFn
