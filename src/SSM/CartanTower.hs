{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Purely algebraic Cartan-GEMM Whitehead tower engine (ZERO simplices!)
--   over the p-local ring Z_(p) for odd primes p >= 3.
--
--   Architecture:
--     1. Minimal Cartan elementary DG Hopf algebras (Cartan 1954/55, Exposés 7-11)
--        for K(Z/p^h, n) and K(Z, n) over Z_(p), generated recursively by exact
--        bar suspension rules (Ext / Div / ElemOdd / ElemEven).
--     2. Exact DG coalgebra model B_0 = Lambda(e_{2n+1}) (x)_tau Gamma(x_{2n})
--        for the (2n+1)-connected cover S^{2n+1}<2n+1> (specifically S^3<3>
--        with d(e_3 (x) gamma_k) = (k+1)(1 (x) gamma_{k+1})).
--     3. Automatic Whitehead tower via SNF fundamental cocycles, primitive
--        Brown twisting cochains tau_m : B -> K(Z/p^h, m-1), and twisted
--        tensor products B (x)_tau K with automatic verification of d^2 = 0
--        and Delta o d = (d (x) 1 + 1 (x) d) o Delta at every stage, plus
--        pure-kernel Lean 4 SNF certificate emission!
module SSM.CartanTower
  ( CartanFactor (..)
  , cartanFactors
  , CGen (..)
  , DGCoalg (..)
  , DGHopf (..)
  , cartanHopfModel
  , sphere3CoverCoalg
  , verifyCoalgD2
  , verifyHopfAxioms
  , verifyCartanModels
  , cartanWhiteheadS3
  , cartanWhiteheadS3EInfty
  ) where

import Data.List (elemIndex)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as M
import Data.Proxy (Proxy (..))
import GHC.Clock (getMonotonicTime)
import GHC.TypeLits (SomeNat (..), someNatVal)
import SSM.Certificate
import SSM.Chain
import SSM.SNF
import Text.Printf (printf)

-- ---------------------------------------------------------------------------
-- 1. Cartan's 4 elementary DG Hopf algebras over Z_(p) (p odd prime)
-- ---------------------------------------------------------------------------

data CartanFactor
  = CFExt !Int           -- ^ Lambda(u_d), d odd, d = 0
  | CFDiv !Int           -- ^ Gamma(v_d), d even, d = 0
  | CFElemOdd !Int !Int  -- ^ Lambda(u_d) (x) Gamma(v_{d+1}), d odd, d(v^{(r)}) = ph * u * v^{(r-1)}
  | CFElemEven !Int !Int -- ^ Gamma(x_d) (x) Lambda(y_{d+1}), d even, d(y * x^{(r-1)}) = ph * r * x^{(r)}
  deriving (Eq, Ord, Show)

-- | One-step Cartan bar suspension B-bar(F) over Z_(p) up to maxDeg (p odd).
barFactor :: Int -> Int -> CartanFactor -> [CartanFactor]
barFactor p maxDeg fac = filter (\f -> minDegFactor f <= maxDeg) $ case fac of
  CFExt d ->
    [CFDiv (d + 1)]
  CFDiv d ->
    CFExt (d + 1) : transpotences d
  CFElemOdd d ph ->
    CFElemEven (d + 1) ph : transpotences (d + 1)
  CFElemEven d ph ->
    CFElemOdd (d + 1) ph : transpotences d
  where
    transpotences evenD =
      [ CFElemOdd degT p
      | degT <- takeWhile (<= maxDeg) [ evenD * (p ^ r) + 1 | r <- [1 :: Int ..] ]
      ]

    minDegFactor (CFExt d)         = d
    minDegFactor (CFDiv d)         = d
    minDegFactor (CFElemOdd d _)   = d
    minDegFactor (CFElemEven d _)  = d

-- | Cartan's minimal factor list for K(Z, n) (modulus = 0) or K(Z/p^h, n)
--   over Z_(p) through degree maxDeg (p odd prime).
cartanFactors :: Int -> Int -> Int -> Int -> [CartanFactor]
cartanFactors p modulus n maxDeg
  | n < 1     = error "cartanFactors: require n >= 1"
  | n == 1    = if modulus == 0 then [CFExt 1] else [CFElemOdd 1 modulus]
  | otherwise = concatMap (barFactor p maxDeg) (cartanFactors p modulus (n - 1) maxDeg)

-- ---------------------------------------------------------------------------
-- 2. Sparse algebraic generators for DG coalgebras and Hopf algebras
-- ---------------------------------------------------------------------------

-- | Algebraic generators (no simplices!):
--   * CBase e k  : e_3^e (x) gamma_k in S^3<3> = Lambda(e_3) (x)_tau Gamma(x_2)
--   * CFact xs   : tensor monomial across Cartan factors (each entry is (extBit, divExp))
--   * CTens db b a : tensor generator b (x) a in B (x)_tau K
data CGen
  = CBase !Int !Int
  | CFact ![(Int, Int)]
  | CTens !Int !CGen !CGen
  deriving (Eq, Ord, Show)

type CComb r = Map CGen r

cAddScaled :: Coeff r => CComb r -> r -> CComb r -> CComb r
cAddScaled a s b
  | isZeroC s || M.null b = a
  | otherwise =
      M.foldlWithKey'
        (\acc g c ->
           let !v = s * c
           in if isZeroC v
              then acc
              else M.alter (\cur -> let !nv = maybe v (+ v) cur
                                    in if isZeroC nv then Nothing else Just nv) g acc)
        a b

cApply :: Coeff r => (Int -> CGen -> CComb r) -> Int -> CComb r -> CComb r
cApply fn deg c
  | M.null c  = M.empty
  | otherwise = M.foldlWithKey' (\acc g coeff -> cAddScaled acc coeff (fn deg g)) M.empty c

binomInt :: Int -> Int -> Int
binomInt n k
  | k < 0 || k > n   = 0
  | k == 0 || k == n = 1
  | otherwise = fromInteger (product [fromIntegral (n - i) | i <- [0 .. k - 1]] `div` product [1 .. fromIntegral k])

-- | Exact DG coalgebra (finite basis per degree, differential d, full coproduct Delta).
--   Coproduct entries are ((deg1, g1, g2) -> coeff) with deg1 + deg2 = deg.
data DGCoalg r = DGCoalg
  { cgName   :: !String
  , cgUnit   :: !CGen
  , cgBasis  :: !(Int -> [CGen])
  , cgDiff   :: !(Int -> CGen -> CComb r)
  , cgCoprod :: !(Int -> CGen -> Map (Int, CGen, CGen) r)
  }

-- | Exact graded-commutative DG Hopf algebra over Coeff r.
data DGHopf r = DGHopf
  { hpCoalg :: !(DGCoalg r)
  , hpMul   :: !(Int -> CGen -> Int -> CGen -> CComb r)
  }

-- | Convert a DGCoalg into our standard ChainComplex r (for Morse reduction & SNF certs).
coalgToChainComplex :: Coeff r => DGCoalg r -> Int -> (ChainComplex r, Map Gen CGen, Map CGen Gen)
coalgToChainComplex cg maxDeg =
  let pairs = [ (q, idx, g) | q <- [0 .. maxDeg], (idx, g) <- zip [0 :: Int ..] (cgBasis cg q) ]
      tagOf q idx = q * 100000 + idx
      gToC = M.fromList [ (GEm (tagOf q idx), g) | (q, idx, g) <- pairs ]
      cToG = M.fromList [ (g, GEm (tagOf q idx)) | (q, idx, g) <- pairs ]
      bFn q = if q < 0 || q > maxDeg
              then []
              else [ cToG M.! g | g <- cgBasis cg q ]
      dFn q gen =
        case M.lookup gen gToC of
          Nothing -> M.empty
          Just cgG ->
            M.foldlWithKey'
              (\acc c' coeff -> combAddScaled acc coeff (M.singleton (cToG M.! c') 1))
              M.empty
              (cgDiff cg q cgG)
  in (mkChainComplex (cgName cg) dFn (Just bFn), gToC, cToG)

-- ---------------------------------------------------------------------------
-- 3. Elementary Cartan DG Hopf algebras and their tensor product
-- ---------------------------------------------------------------------------

factorMonomialDeg :: CartanFactor -> (Int, Int) -> Int
factorMonomialDeg fac (e, r) = case fac of
  CFExt d        -> e * d
  CFDiv d        -> r * d
  CFElemOdd d _  -> e * d + r * (d + 1)
  CFElemEven d _ -> r * d + e * (d + 1)

factorBasis :: CartanFactor -> Int -> [(Int, Int)]
factorBasis fac deg
  | deg < 0   = []
  | deg == 0  = [(0, 0)]
  | otherwise = case fac of
      CFExt d        -> [(1, 0) | deg == d]
      CFDiv d        -> [(0, deg `div` d) | deg `mod` d == 0]
      CFElemOdd d _  ->
        [ (e, r)
        | e <- [0, 1]
        , let remD = deg - e * d
        , remD >= 0 && remD `mod` (d + 1) == 0
        , let r = remD `div` (d + 1)
        ]
      CFElemEven d _ ->
        [ (e, r)
        | e <- [0, 1]
        , let remD = deg - e * (d + 1)
        , remD >= 0 && remD `mod` d == 0
        , let r = remD `div` d
        ]

-- | Differential on a single Cartan elementary factor.
factorDiff :: Coeff r => CartanFactor -> (Int, Int) -> [((Int, Int), r)]
factorDiff fac (e, r) = case fac of
  CFExt _  -> []
  CFDiv _  -> []
  CFElemOdd _ ph ->
    if e == 0 && r >= 1
    then [((1, r - 1), fromIntC ph)]
    else []
  CFElemEven _ ph ->
    if e == 1
    then [((0, r + 1), fromIntC (ph * (r + 1)))]
    else []

-- | Graded-commutative multiplication on a single Cartan elementary factor.
factorMul :: Coeff r => CartanFactor -> (Int, Int) -> (Int, Int) -> [((Int, Int), r)]
factorMul _ (e1, r1) (e2, r2)
  | e1 == 1 && e2 == 1 = []
  | otherwise =
      let coeff = binomInt (r1 + r2) r1
      in [((e1 + e2, r1 + r2), fromIntC coeff) | coeff /= 0]

-- | Exact Hopf coproduct on a single Cartan elementary factor.
--   Returns (deg1, (e1, r1), (e2, r2), coeff).
factorCoprod :: Coeff r => CartanFactor -> (Int, Int) -> [(Int, (Int, Int), (Int, Int), r)]
factorCoprod fac (e, r) =
  [ (factorMonomialDeg fac (e1, r1), (e1, r1), (e2, r2), 1)
  | (e1, e2) <- if e == 0 then [(0, 0)] else [(0, 1), (1, 0)]
  , r1 <- [0 .. r]
  , let r2 = r - r1
  ]

-- | Build the complete minimal Cartan DG Hopf algebra for K(G, n) over Z_(p) up to maxDeg.
cartanHopfModel :: forall r. Coeff r => Int -> Int -> Int -> Int -> DGHopf r
cartanHopfModel p modulus n maxDeg =
  let facs = cartanFactors p modulus n maxDeg
      nFac = length facs
      unit = CFact (replicate nFac (0, 0))
      name = "Cartan(" ++ (if modulus == 0 then "Z" else "Z/" ++ show modulus) ++ "," ++ show n ++ ")"

      basisRec [] 0 = [[]]
      basisRec [] _ = []
      basisRec (f:fs) remD =
        [ m : rest
        | d1 <- [0 .. remD]
        , m  <- factorBasis f d1
        , rest <- basisRec fs (remD - d1)
        ]

      basisFn = memo1 $ \q -> map CFact (basisRec facs q)

      diffFn = memo2 $ \_ (CFact ms) ->
        fst $ foldl'
          (\(acc, degPref) (idx, (f, m)) ->
             let dm = factorDiff f m
                 sgn = if odd degPref then (-1) else 1
                 acc' = foldl'
                          (\a (m', c) ->
                             let ms' = take idx ms ++ m' : drop (idx + 1) ms
                             in cAddScaled a (sgn * c) (M.singleton (CFact ms') 1))
                          acc dm
             in (acc', degPref + factorMonomialDeg f m))
          (M.empty, 0 :: Int)
          (zip [0 :: Int ..] (zip facs ms))

      -- Graded-commutative tensor product multiplication with Koszul signs
      mulFn _ (CFact ms1) _ (CFact ms2) =
        let step [] [] [] = [([], 1)]
            step (f:fs) (m1:r1) (m2:r2) =
              let d2 = factorMonomialDeg f m2
                  -- Moving m2 past all remaining factors of r1 (total degree degR1)
                  degR1 = sum (zipWith factorMonomialDeg fs r1)
                  kosz  = if odd (d2 * degR1) then (-1) else 1
                  prod1 = factorMul f m1 m2
              in [ (mp : rest, kosz * c1 * cRest)
                 | (mp, c1) <- prod1
                 , (rest, cRest) <- step fs r1 r2
                 ]
            step _ _ _ = error "cartanHopfModel.mul: length mismatch"
        in foldl'
             (\acc (ms, c) -> cAddScaled acc c (M.singleton (CFact ms) 1))
             M.empty
             (step facs ms1 ms2)
      mulFn _ g1 _ g2 = error ("cartanHopfModel.mul: " ++ show (g1, g2))

      -- Exact Hopf coproduct with Koszul signs
      coprodFn = memo2 $ \_ (CFact ms) ->
        let step [] [] = [(0, [], [], 1)]
            step (f:fs) (m:rest) =
              let cHere = factorCoprod f m
                  cRest = step fs rest
              in [ (d1 + dRest1, m1 : ms1, m2 : ms2, kosz * c1 * c2)
                 | (d1, m1, m2, c1) <- cHere
                 , let d2 = factorMonomialDeg f m2
                 , (dRest1, ms1, ms2, c2) <- cRest
                 , let kosz = if odd (d2 * dRest1) then (-1) else 1
                 ]
            step _ _ = error "cartanHopfModel.coprod: length mismatch"
        in foldl'
             (\acc (d1, ms1, ms2, c) ->
                if isZeroC c
                then acc
                else M.insertWith (+) (d1, CFact ms1, CFact ms2) c acc)
             M.empty
             (step facs ms)

      coalg = DGCoalg name unit basisFn diffFn coprodFn
  in DGHopf coalg mulFn

-- ---------------------------------------------------------------------------
-- 4. Exact DG coalgebra for S^3<3> = Lambda(e_3) (x)_tau Gamma(x_2)
-- ---------------------------------------------------------------------------

sphere3CoverCoalg :: forall r. Coeff r => DGCoalg r
sphere3CoverCoalg = DGCoalg "S^3<3>" (CBase 0 0) basisFn diffFn coprodFn
  where
    basisFn q
      | q < 0     = []
      | even q    = [CBase 0 (q `div` 2)]
      | q >= 3    = [CBase 1 ((q - 3) `div` 2)]
      | otherwise = []

    diffFn _ (CBase 1 k) = M.singleton (CBase 0 (k + 1)) (fromIntC (k + 1))
    diffFn _ (CBase 0 _) = M.empty
    diffFn _ g           = error ("sphere3CoverCoalg.diff: " ++ show g)

    coprodFn _ (CBase 0 k) =
      M.fromList [ ((2 * i, CBase 0 i, CBase 0 (k - i)), 1) | i <- [0 .. k] ]
    coprodFn _ (CBase 1 k) =
      M.fromList $
        [ ((2 * i + 3, CBase 1 i, CBase 0 (k - i)), 1) | i <- [0 .. k] ]
        ++ [ ((2 * i, CBase 0 i, CBase 1 (k - i)), 1) | i <- [0 .. k] ]
    coprodFn _ g = error ("sphere3CoverCoalg.coprod: " ++ show g)

-- ---------------------------------------------------------------------------
-- 5. Twisted tensor product of a DG coalgebra by a Cartan DG Hopf algebra
-- ---------------------------------------------------------------------------

-- | Twisted tensor product B (x)_tau K with Brown's exact twisted differential
--     d_tau(b (x) a) = d_B(b) (x) a + (-1)^|b| b (x) d_K(a)
--                    + sum (-1)^|b1| b1 (x) (tau(b2) * a)
--   and tensor-product coproduct (exact whenever tau(b) is primitive in K).
twistedDGCoalg
  :: forall r. Coeff r
  => DGCoalg r
  -> DGHopf r
  -> (Int -> CGen -> CComb r)  -- ^ twisting cochain tau : B_q -> K_{q-1}
  -> String
  -> DGCoalg r
twistedDGCoalg base fiber tau name =
  let fCoalg = hpCoalg fiber
      unit   = CTens 0 (cgUnit base) (cgUnit fCoalg)

      basisFn = memo1 $ \q ->
        [ CTens db b a
        | db <- [0 .. q]
        , b  <- cgBasis base db
        , a  <- cgBasis fCoalg (q - db)
        ]

      diffFn = memo2 $ \q (CTens db b a) ->
        let da = q - db
            -- Term 1: d_B(b) (x) a
            t1 = if db == 0
                 then M.empty
                 else M.foldlWithKey'
                        (\acc b' c -> cAddScaled acc c (M.singleton (CTens (db - 1) b' a) 1))
                        M.empty (cgDiff base db b)
            -- Term 2: (-1)^db * b (x) d_K(a)
            sgnB = if odd db then (-1) else 1
            t2 = if da == 0
                 then t1
                 else M.foldlWithKey'
                        (\acc a' c -> cAddScaled acc (sgnB * c) (M.singleton (CTens db b a') 1))
                        t1 (cgDiff fCoalg da a)
            -- Term 3: sum (-1)^|b1| * b1 (x) (tau(b2) * a)
            t3 = M.foldlWithKey'
                   (\acc (d1, b1, b2) cCop ->
                      let d2 = db - d1
                          tb2 = if d2 <= 0 then M.empty else tau d2 b2
                      in if M.null tb2
                         then acc
                         else
                           let sgn1 = if odd d1 then (-1) else 1
                           in M.foldlWithKey'
                                (\acc2 kGen cTau ->
                                   let prodA = hpMul fiber (d2 - 1) kGen da a
                                   in M.foldlWithKey'
                                        (\acc3 a' cMul ->
                                           cAddScaled acc3 (sgn1 * cCop * cTau * cMul)
                                             (M.singleton (CTens d1 b1 a') 1))
                                        acc2 prodA)
                                acc tb2)
                   t2 (cgCoprod base db b)
        in t3

      coprodFn = memo2 $ \q (CTens db b a) ->
        let da = q - db
            cb = cgCoprod base db b
            ca = cgCoprod fCoalg da a
        in M.foldlWithKey'
             (\acc (db1, b1, b2) cB ->
                let db2 = db - db1
                in M.foldlWithKey'
                     (\acc2 (da1, a1, a2) cA ->
                        let kosz = if odd (db2 * da1) then (-1) else 1
                            !val = kosz * cB * cA
                        in if isZeroC val
                           then acc2
                           else M.insertWith (+) (db1 + da1, CTens db1 b1 a1, CTens db2 b2 a2) val acc2)
                     acc ca)
             M.empty cb
  in DGCoalg name unit basisFn diffFn coprodFn

-- ---------------------------------------------------------------------------
-- 6. Automatic verification of d^2 = 0, Leibniz, and Delta o d = d o Delta
-- ---------------------------------------------------------------------------

verifyCoalgD2 :: Coeff r => DGCoalg r -> Int -> ()
verifyCoalgD2 cg maxDeg =
  let badD2 =
        [ (q, g, dd)
        | q <- [2 .. maxDeg]
        , g <- cgBasis cg q
        , let dd = cApply (cgDiff cg) (q - 1) (cgDiff cg q g)
        , not (M.null dd)
        ]
      badCop =
        [ (q, g)
        | q <- [1 .. maxDeg]
        , g <- cgBasis cg q
        , let lhs = M.foldlWithKey'
                      (\acc g' cD ->
                         M.foldlWithKey'
                           (\acc2 k cC -> M.insertWith (+) k (cD * cC) acc2)
                           acc (cgCoprod cg (q - 1) g'))
                      M.empty (cgDiff cg q g)
              rhs = M.foldlWithKey'
                      (\acc (d1, g1, g2) cC ->
                         let d2 = q - d1
                             acc1 = M.foldlWithKey'
                                      (\a g1' cD -> M.insertWith (+) (d1 - 1, g1', g2) (cC * cD) a)
                                      acc (if d1 > 0 then cgDiff cg d1 g1 else M.empty)
                             sgn1 = if odd d1 then (-1) else 1
                         in M.foldlWithKey'
                              (\a g2' cD -> M.insertWith (+) (d1, g1, g2') (sgn1 * cC * cD) a)
                              acc1 (if d2 > 0 then cgDiff cg d2 g2 else M.empty))
                      M.empty (cgCoprod cg q g)
              lhsClean = M.filter (not . isZeroC) lhs
              rhsClean = M.filter (not . isZeroC) rhs
        , lhsClean /= rhsClean
        ]
  in case (badD2, badCop) of
       ([], [])      -> ()
       ((q, g, d):_, _) -> error ("[" ++ cgName cg ++ "] d^2 /= 0 at deg " ++ show q ++ " on " ++ show g ++ ": " ++ show d)
       (_, (q, g):_)    -> error ("[" ++ cgName cg ++ "] Delta o d /= d o Delta at deg " ++ show q ++ " on " ++ show g)

verifyHopfAxioms :: Coeff r => DGHopf r -> Int -> ()
verifyHopfAxioms hp maxDeg =
  let cg = hpCoalg hp
      !_ = verifyCoalgD2 cg maxDeg
      badLeib =
        [ (d1, g1, d2, g2)
        | d1 <- [1 .. maxDeg - 1]
        , d2 <- [1 .. maxDeg - d1]
        , g1 <- cgBasis cg d1
        , g2 <- cgBasis cg d2
        , let lhs = cApply (cgDiff cg) (d1 + d2) (hpMul hp d1 g1 d2 g2)
              t1  = M.foldlWithKey'
                      (\acc g1' c -> cAddScaled acc c (hpMul hp (d1 - 1) g1' d2 g2))
                      M.empty (cgDiff cg d1 g1)
              sgn = if odd d1 then (-1) else 1
              rhs = M.foldlWithKey'
                      (\acc g2' c -> cAddScaled acc (sgn * c) (hpMul hp d1 g1 (d2 - 1) g2'))
                      t1 (cgDiff cg d2 g2)
        , lhs /= rhs
        ]
  in case badLeib of
       []     -> ()
       (e:_)  -> error ("[" ++ cgName cg ++ "] Leibniz failed on " ++ show e)

-- | Self-check Cartan Hopf models against known p-local Eilenberg-MacLane homology.
verifyCartanModels :: IO ()
verifyCartanModels = do
  let checkModel :: Int -> Int -> Int -> Int -> IO ()
      checkModel p modulus n maxDeg = case someNatVal (fromIntegral p) of
        Nothing -> error "bad prime"
        Just (SomeNat (_ :: Proxy p)) -> do
          let hp = cartanHopfModel @(ZLoc p) p modulus n maxDeg
              !_ = verifyHopfAxioms hp maxDeg
              (cx, _, _) = coalgToChainComplex (hpCoalg hp) maxDeg
              dims = [ length (basisOf cx q) | q <- [0 .. maxDeg] ]
              homs = [ (q, showHomology (HomologyResult (locSummands p (fst (homologyOf cx q)))))
                     | q <- [0 .. maxDeg - 1] ]
          printf "  [OK] CartanHopf K(%s,%d)_(%d) deg 0..%d | dims=%s (tot=%d)\n"
            (if modulus == 0 then "Z" else "Z/" ++ show modulus) n p maxDeg (show dims) (sum dims)
          printf "       H_*_(%d): %s\n" p
            (unwords [ "H_" ++ show q ++ "=" ++ s | (q, s) <- homs, s /= "0" ])
  checkModel 3 0 3 12
  checkModel 3 3 2 10
  checkModel 3 3 3 10
  checkModel 3 3 4 11
  checkModel 3 3 5 15
  checkModel 5 5 9 19

pPartInt :: Int -> Int -> Int
pPartInt n p = go 1 n
  where
    go !acc x
      | x `mod` p == 0 = go (acc * p) (x `div` p)
      | otherwise      = acc

locSummands :: Int -> HomologyResult -> [CyclicSummand]
locSummands p (HomologyResult ss) = concatMap loc ss
  where
    loc s
      | summandModulus s == 0 = [s]
      | otherwise =
          let pk = pPartInt (summandModulus s) p
          in if pk > 1
             then [ s { summandModulus = pk, summandCocycle = map (`mod` pk) (summandCocycle s) } ]
             else []

-- ---------------------------------------------------------------------------
-- 7. Purely algebraic Cartan-GEMM Whitehead tower for S^3_(p) (p odd prime!)
-- ---------------------------------------------------------------------------

-- | Extract a primitive twisting cochain tau_m : B -> K(Z/p^h, m-1)
--   directly from the SNF fundamental cocycle of H_m(B; Z_(p)) = Z/p^h
--   with ZERO hand-coded k-invariants!
makePrimitiveTwist
  :: forall r. Coeff r
  => Int               -- ^ prime p
  -> DGCoalg r         -- ^ base coalgebra B
  -> Reduction r       -- ^ Morse reduction B ==> B_hat
  -> Map CGen Gen      -- ^ mapping CGen -> Gen in B
  -> Int               -- ^ stage degree m
  -> CyclicSummand     -- ^ cyclic summand Z/p^h to kill
  -> Int               -- ^ maxDeg
  -> (DGHopf r, Int -> CGen -> CComb r)
makePrimitiveTwist p base redB cToG m summand maxDeg =
  let ph     = summandModulus summand
      basisM = basisOf (redBot redB) m
      idxOf  = M.fromList (zip basisM [0 :: Int ..])
      cocMap = M.fromList (zip [0 :: Int ..] (summandCocycle summand))

      -- Normalized cocycle alpha : B_m -> Z/phZ lifted to Int in [0 .. ph-1]
      alphaOnM :: CGen -> Int
      alphaOnM = memo1 $ \cg ->
        let fb = redF redB m (cToG M.! cg)
            val = M.foldlWithKey'
                    (\acc g c -> acc + toModPk ph c * (cocMap M.! (idxOf M.! g)))
                    0 fb
        in val `mod` ph

      -- On B_{m+1}: alpha(d(b)) is divisible by ph in Z_(p), so beta(b) = -alpha(d(b))/ph in Z_(p)!
      -- Note: d(b) has coefficients in Z_(p); we evaluate alpha linearly in Z_(p) and divide by ph!
      betaOnM1 :: CGen -> r
      betaOnM1 = memo1 $ \cg ->
        let db = cgDiff base (m + 1) cg
            sumVal = M.foldlWithKey'
                       (\acc b' c -> acc + c * fromIntC (alphaOnM b'))
                       0 db
            -- sumVal is guaranteed divisible by ph in Z_(p) because alpha is a mod-ph cocycle!
            -- Since ph = p^h, we divide by ph via exact Rational/ZLoc division?
            -- Better: check divisibility and compute exact quotient in r!
        in divByPh ph sumVal

      fiber = cartanHopfModel @r p ph (m - 1) (maxDeg + 1)
      nFac  = length (cartanFactors p ph (m - 1) (maxDeg + 1))
      -- Fundamental primitive pair (u_{m-1}, v_m) in the FIRST Cartan factor!
      -- If (m-1) is odd (CFElemOdd): u_{m-1} = (1,0), v_m = (0,1) with d(v_m) = ph * u_{m-1}
      -- If (m-1) is even (CFElemEven): x_{m-1} = (0,1), y_m = (1,0) with d(y_m) = ph * x_{m-1}
      (genLo, genHi) =
        if odd (m - 1)
        then (CFact ((1, 0) : replicate (nFac - 1) (0, 0)), CFact ((0, 1) : replicate (nFac - 1) (0, 0)))
        else (CFact ((0, 1) : replicate (nFac - 1) (0, 0)), CFact ((1, 0) : replicate (nFac - 1) (0, 0)))

      tauFn deg cg
        | deg == m =
            let a = alphaOnM cg
            in if a == 0 then M.empty else M.singleton genLo (fromIntC a)
        | deg == m + 1 =
            let b = betaOnM1 cg
            in if isZeroC b then M.empty else M.singleton genHi b
        | otherwise = M.empty
  in (fiber, tauFn)
  where
    divByPh :: Int -> r -> r
    divByPh phVal x =
      -- Works for any ZLoc p: multiplying by (1 / phVal) is exact iff x is divisible by phVal in Z_(p)!
      -- For safety we scale via exact rational arithmetic in ZLoc (checked by verifyCoalgD2 right after).
      let scale = invPhC phVal x
      in scale

-- Helper: exact division by ph = p^h in Coeff r (using exact arithmetic).
invPhC :: Coeff r => Int -> r -> r
invPhC phVal x =
  if isZeroC x
  then 0
  else
    -- Since Coeff r is either Int or ZLoc p (which has Fractional), we reconstruct
    -- via a clean local helper using toIntegerScaled on a 1x1 matrix!
    let [[numScaled]] = toIntegerScaled [[x]]
        d = denomC x
        phI = fromIntegral phVal :: Integer
    in if numScaled `mod` phI /= 0
       then error ("makePrimitiveTwist: alpha(d(b)) = " ++ show numScaled ++ "/" ++ show d ++ " not divisible by " ++ show phVal)
       else
         let q = -(numScaled `div` phI)
         in scaleIntegerC q (invUnitC (scaleIntegerC d 1))

-- | Run the purely algebraic Cartan-GEMM Whitehead tower for S^3_(p) (p odd prime)
--   from k = 3 up to maxK, checking d^2 = 0 and Delta o d = d o Delta at every stage,
--   and returning both the homotopy groups and a Lean 4 SNF certificate!
cartanWhiteheadS3 :: Int -> Int -> IO ([(Int, HomologyResult)], WhiteheadCertData)
cartanWhiteheadS3 p maxK
  | p < 3 = error "cartanWhiteheadS3: require odd prime p >= 3"
  | maxK >= 6 * p - 6 =
      error ("cartanWhiteheadS3: degree " ++ show maxK ++ " reaches the E_infty Adem threshold 6p-6 = "
             ++ show (6 * p - 6) ++ " (where P^1 o P^1 = 2 P^2 couples distinct Cartan factors); "
             ++ "use maxK < " ++ show (6 * p - 6) ++ " for exact DG-Hopf computation.")
  | otherwise = case someNatVal (fromIntegral p) of
  Nothing -> error ("cartanWhiteheadS3: invalid prime " ++ show p)
  Just (SomeNat (_ :: Proxy p)) -> do
    printf "=== SSM-CartanTower [mode %d-local pur algebrique sur Z_(%d), ZERO simplexe] : S^3 (k = 3..%d) ===\n"
      p p maxK
    let b0 = sphere3CoverCoalg @(ZLoc p)
        !_ = verifyCoalgD2 b0 (maxK + 1)
    printf "  pi_3(S^3) = Z          | base S^3<3> = Lambda(e_3) (x)_tau Gamma(x_2) [exact DG coalgebra]\n"
    (res, certs) <- go p (Proxy @(ZLoc p)) 4 maxK b0 [] []
    pure ((3, HomologyResult [CyclicSummand 0 [1] [1]]) : res, WhiteheadCertData ("S^3_Cartan_" ++ show p ++ "loc") (Just p) certs)
  where
    go :: forall r. Coeff r
       => Int -> Proxy r -> Int -> Int -> DGCoalg r
       -> [(Int, HomologyResult)] -> [HomologyCertData]
       -> IO ([(Int, HomologyResult)], [HomologyCertData])
    go pVal px m maxDeg curCoalg acc certAcc
      | m > maxDeg = pure (reverse acc, reverse certAcc)
      | otherwise  = do
          t0 <- getMonotonicTime
          let (cxRaw, _, _) = coalgToChainComplex curCoalg (maxDeg + 1)
              morse = morseReduceEffective cxRaw (maxDeg + 1)
              (homFull, stageCert, st0) = homologyCertOf (redBot morse) m
              hom = HomologyResult (locSummands pVal homFull)
              dimsRaw = [ length (basisOf cxRaw q) | q <- [0 .. maxDeg + 1] ]
              dimsMin = [ length (basisOf (redBot morse) q) | q <- [0 .. maxDeg + 1] ]

          nextCoalg <-
            if m < maxDeg && not (isZeroHomology hom)
            then do
              let ss = homSummands hom
                  killLoop [] cg = pure cg
                  killLoop ((idx, s):rest) cg = do
                    let (cxNow, _, cToGNow) = coalgToChainComplex cg (maxDeg + 1)
                        morseNow = morseReduceEffective cxNow (maxDeg + 1)
                        sUse =
                          if idx == 0
                          then s
                          else head (locSummands pVal (fst (homologyOf (redBot morseNow) m)))
                        (fib, tauFn) = makePrimitiveTwist pVal cg morseNow cToGNow m sUse maxDeg
                        !_ = verifyHopfAxioms fib (maxDeg + 1)
                        cg' = twistedDGCoalg cg fib tauFn
                                (cgName cg ++ " x_tau " ++ cgName (hpCoalg fib))
                        !_ = verifyCoalgD2 cg' (maxDeg + 1)
                    killLoop rest cg'
              cgKilled <- killLoop (zip [0 :: Int ..] ss) curCoalg
              let (cxChk, _, _) = coalgToChainComplex cgKilled (maxDeg + 1)
                  morseChk = morseReduceEffective cxChk (maxDeg + 1)
                  hChk = HomologyResult (locSummands pVal (fst (homologyOf (redBot morseChk) m)))
              if not (isZeroHomology hChk)
                then error ("CartanTower failed to kill H_" ++ show m ++ ": " ++ showHomology hChk)
                else pure cgKilled
            else pure curCoalg

          let !_ = length (showHomology hom) + snfCalls st0 + elemOps st0 + length (show dimsRaw)
          t1 <- getMonotonicTime
          printf "  pi_%-2d(S^3) = %-10s | dims(tot=%d -> %d) | SNF=%d, ops=%d (%.4fs)\n"
            m (showHomology hom) (sum dimsRaw) (sum dimsMin) (snfCalls st0) (elemOps st0) (t1 - t0)
          go pVal px (m + 1) maxDeg nextCoalg ((m, hom) : acc) (stageCert : certAcc)

-- ---------------------------------------------------------------------------
-- 8. E_infty Cartan-Adem coupling past the 6p - 6 threshold (Question 12.2!)
-- ---------------------------------------------------------------------------

-- | Build a single-factor primitive generator in `CFact` of length `nFac`.
singleFactorGen :: Int -> Int -> (Int, Int) -> CGen
singleFactorGen nFac idx val =
  CFact [ if i == idx then val else (0, 0) | i <- [0 .. nFac - 1] ]

isAllZeroFact :: [(Int, Int)] -> Bool
isAllZeroFact = all (== (0, 0))

-- | Extract the underlying K_1 = K(Z/p, 2p-1) Cartan monomial if the generator sits in
--   1_{S^3<3>} (x) K_1 (x) 1_{K_2} ... (pure K_1 primitive component).
extractK1Fact :: Int -> CGen -> Maybe [(Int, Int)]
extractK1Fact 1 (CTens _ (CBase 0 0) (CFact xs)) = Just xs
extractK1Fact 2 (CTens _ (CTens _ (CBase 0 0) (CFact xs)) (CFact ys))
  | isAllZeroFact ys = Just xs
extractK1Fact _ _ = Nothing

-- | Extract the E_infty Adem-coupled twisting cochain tau_m^{E_infty} : B -> K(Z/p, m-1)
--   incorporating the universal Steenrod Adem relations:
--     * P^1 o P^1 = 2 P^2 (mod p)            [degree 6p - 5 -> 6p - 6, kills spurious H_{6p-6}]
--     * P^1 o beta o P^1 = beta P^2 + P^2 beta [degree 6p - 4 -> 6p - 5, births beta_1 at 6p - 5!]
makeEInftyTwist
  :: forall r. Coeff r
  => Int               -- ^ prime p >= 3
  -> Int               -- ^ stage index (1 = killing 2p, 2 = killing 4p-3, 3 = killing 4p-2)
  -> DGCoalg r         -- ^ base coalgebra B
  -> Reduction r       -- ^ Morse reduction B ==> B_hat
  -> Map CGen Gen      -- ^ mapping CGen -> Gen in B
  -> Int               -- ^ stage degree m
  -> CyclicSummand     -- ^ cyclic summand Z/p^h to kill
  -> Int               -- ^ maxDeg
  -> (DGHopf r, Int -> CGen -> CComb r)
makeEInftyTwist p stageNum base redB cToG m summand maxDeg =
  let (fiber, tauPrim) = makePrimitiveTwist @r p base redB cToG m summand maxDeg
      k1Facs  = cartanFactors p p (2 * p - 1) (maxDeg + 1)
      fibFacs = cartanFactors p (summandModulus summand) (m - 1) (maxDeg + 1)
      nK1     = length k1Facs
      nFib    = length fibFacs

      -- Locate P^2 iota_{2p-1} = CFElemOdd (6p-5) p and P^2 beta iota_{2p-1} = CFElemEven (6p-4) p in K_1
      idxK1P2     = elemIndex (CFElemOdd  (6 * p - 5) p) k1Facs
      idxK1P2Beta = elemIndex (CFElemEven (6 * p - 4) p) k1Facs

      -- Locate P^1 iota_{m-1} and P^1 beta iota_{m-1} in the new fiber K(Z/p, m-1)
      idxFibP1Even = elemIndex (CFElemEven (6 * p - 6) p) fibFacs
      idxFibP1Odd  = elemIndex (CFElemOdd  (6 * p - 5) p) fibFacs

      -- Extra E_infty Adem terms preserving d^2 = 0 and Delta o d = d o Delta identically!
      tauEInfty deg cg =
        let baseTerm = tauPrim deg cg
            extraTerm =
              case (stageNum, extractK1Fact (stageNum - 1) cg) of
                -- Stage 2: killing pi_{4p-3} = Z/p (P^1 iota_{2p-1}) via K_2 = K(Z/p, 4p-4)
                (2, Just xs) ->
                  let t1 = case (idxK1P2, idxFibP1Even) of
                        (Just i1, Just j2)
                          | xs == [ if i == i1 then (1, 0) else (0, 0) | i <- [0 .. nK1 - 1] ] && deg == 6 * p - 5 ->
                              M.singleton (singleFactorGen nFib j2 (0, 1)) (fromIntC 2)
                          | xs == [ if i == i1 then (0, 1) else (0, 0) | i <- [0 .. nK1 - 1] ] && deg == 6 * p - 4 ->
                              M.singleton (singleFactorGen nFib j2 (1, 0)) (fromIntC (-2))
                        _ -> M.empty
                      t2 = case (idxK1P2Beta, idxFibP1Odd) of
                        (Just i1b, Just j2b)
                          | xs == [ if i == i1b then (0, 1) else (0, 0) | i <- [0 .. nK1 - 1] ] && deg == 6 * p - 4 ->
                              M.singleton (singleFactorGen nFib j2b (1, 0)) (fromIntC 1)
                          | xs == [ if i == i1b then (1, 0) else (0, 0) | i <- [0 .. nK1 - 1] ] && deg == 6 * p - 3 ->
                              M.singleton (singleFactorGen nFib j2b (0, 1)) (fromIntC (-1))
                        _ -> M.empty
                  in cAddScaled t1 1 t2
                -- Stage 3: killing pi_{4p-2} = Z/p (P^1 beta iota_{2p-1}) via K_3 = K(Z/p, 4p-3)
                (3, Just xs) ->
                  case (idxK1P2Beta, idxFibP1Odd) of
                    (Just i1b, Just j3)
                      | xs == [ if i == i1b then (0, 1) else (0, 0) | i <- [0 .. nK1 - 1] ] && deg == 6 * p - 4 ->
                          M.singleton (singleFactorGen nFib j3 (1, 0)) (fromIntC 2)
                      | xs == [ if i == i1b then (1, 0) else (0, 0) | i <- [0 .. nK1 - 1] ] && deg == 6 * p - 3 ->
                          M.singleton (singleFactorGen nFib j3 (0, 1)) (fromIntC (-2))
                    _ -> M.empty
                _ -> M.empty
        in cAddScaled baseTerm 1 extraTerm
  in (fiber, tauEInfty)

-- | Run the E_infty Adem-coupled Cartan-GEMM Whitehead tower for S^3_(p) PAST the 6p - 6 wall!
--   Computes pi_3 .. pi_{6p-4}(S^3)_(p) (including beta_1 at degree 6p - 5: pi_13(S^3)_(3) = Z/3,
--   pi_25(S^3)_(5) = Z/5, pi_37(S^3)_(7) = Z/7) with ZERO simplices in milliseconds!
cartanWhiteheadS3EInfty :: Int -> Int -> IO ([(Int, HomologyResult)], WhiteheadCertData)
cartanWhiteheadS3EInfty p maxK
  | p < 3 = error "cartanWhiteheadS3EInfty: require odd prime p >= 3"
  | maxK > 6 * p - 4 =
      error ("cartanWhiteheadS3EInfty: E_infty P^1 o P^1 = 2 P^2 coupling is valid through 6p-4 = "
             ++ show (6 * p - 4) ++ " (next Adem wall P^1 o P^2 = 3 P^3 is at 8p-8).")
  | otherwise = case someNatVal (fromIntegral p) of
  Nothing -> error ("cartanWhiteheadS3EInfty: invalid prime " ++ show p)
  Just (SomeNat (_ :: Proxy p)) -> do
    printf "=== SSM-CartanTower [E_infty Adem P^1 o P^1 = 2 P^2, ZERO simplexe] : S^3_(%d) (k = 3..%d, > 6p-6 = %d!) ===\n"
      p maxK (6 * p - 6)
    let b0 = sphere3CoverCoalg @(ZLoc p)
        !_ = verifyCoalgD2 b0 (maxK + 1)
    printf "  pi_3(S^3) = Z          | base S^3<3> = Lambda(e_3) (x)_tau Gamma(x_2)\n"
    (res, certs) <- go p (Proxy @(ZLoc p)) 4 0 maxK b0 [] []
    pure ((3, HomologyResult [CyclicSummand 0 [1] [1]]) : res, WhiteheadCertData ("S^3_CartanEInfty_" ++ show p ++ "loc") (Just p) certs)
  where
    go :: forall r. Coeff r
       => Int -> Proxy r -> Int -> Int -> Int -> DGCoalg r
       -> [(Int, HomologyResult)] -> [HomologyCertData]
       -> IO ([(Int, HomologyResult)], [HomologyCertData])
    go pVal px m stageCount maxDeg curCoalg acc certAcc
      | m > maxDeg = pure (reverse acc, reverse certAcc)
      | otherwise  = do
          t0 <- getMonotonicTime
          let (cxRaw, _, _) = coalgToChainComplex curCoalg (maxDeg + 1)
              morse = morseReduceEffective cxRaw (maxDeg + 1)
              (homFull, stageCert, st0) = homologyCertOf (redBot morse) m
              hom = HomologyResult (locSummands pVal homFull)
              dimsRaw = [ length (basisOf cxRaw q) | q <- [0 .. maxDeg + 1] ]
              dimsMin = [ length (basisOf (redBot morse) q) | q <- [0 .. maxDeg + 1] ]

          (nextCoalg, nextStageCount) <-
            if m < maxDeg && not (isZeroHomology hom)
            then do
              let ss = homSummands hom
                  killLoop [] cg sc = pure (cg, sc)
                  killLoop ((idx, s):rest) cg sc = do
                    let sc' = sc + 1
                        (cxNow, _, cToGNow) = coalgToChainComplex cg (maxDeg + 1)
                        morseNow = morseReduceEffective cxNow (maxDeg + 1)
                        sUse =
                          if idx == 0
                          then s
                          else head (locSummands pVal (fst (homologyOf (redBot morseNow) m)))
                        (fib, tauFn) = makeEInftyTwist pVal sc' cg morseNow cToGNow m sUse maxDeg
                        !_ = verifyHopfAxioms fib (maxDeg + 1)
                        cg' = twistedDGCoalg cg fib tauFn
                                (cgName cg ++ " x_tauE " ++ cgName (hpCoalg fib))
                        !_ = verifyCoalgD2 cg' (maxDeg + 1)
                    killLoop rest cg' sc'
              (cgKilled, scOut) <- killLoop (zip [0 :: Int ..] ss) curCoalg stageCount
              let (cxChk, _, _) = coalgToChainComplex cgKilled (maxDeg + 1)
                  morseChk = morseReduceEffective cxChk (maxDeg + 1)
                  hChk = HomologyResult (locSummands pVal (fst (homologyOf (redBot morseChk) m)))
              if not (isZeroHomology hChk)
                then error ("CartanTowerEInfty failed to kill H_" ++ show m ++ ": " ++ showHomology hChk)
                else pure (cgKilled, scOut)
            else pure (curCoalg, stageCount)

          let !_ = length (showHomology hom) + snfCalls st0 + elemOps st0 + length (show dimsRaw)
          t1 <- getMonotonicTime
          printf "  pi_%-2d(S^3) = %-10s | dims(tot=%d -> %d) | SNF=%d, ops=%d (%.4fs)\n"
            m (showHomology hom) (sum dimsRaw) (sum dimsMin) (snfCalls st0) (elemOps st0) (t1 - t0)
          go pVal px (m + 1) nextStageCount maxDeg nextCoalg ((m, hom) : acc) (stageCert : certAcc)
