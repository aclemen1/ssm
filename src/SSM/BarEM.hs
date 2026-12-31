{-# LANGUAGE BangPatterns #-}

{-|
Module      : SSM.BarEM
Description : Effective Derived Left Kan Extension via Filtered Bilateral Bar
              Construction B(Z, A, Z) and Eilenberg-Moore Spectral Sequence
              (with exact d_1, d_2 differentials & triple Massey zig-zag witnesses).
-}
module SSM.BarEM
  ( AugDGA (..)
  , verifyDGA
  , bilateralBarCx
  , dgaExteriorS1
  , dgaTruncPolyCP2
  , dgaMasseyNonFormal
  , runBarEMDemo
  ) where

import Data.Map.Strict (Map)
import Data.Map.Strict qualified as M
import SSM.Spectral
import Text.Printf (printf)

-- ---------------------------------------------------------------------------
-- 1. Finite augmented connected homological DGA (A, mu, d_A) over Z
--    Augmentation ideal A_bar has generators 0 .. (n-1), each with deg >= 1.
-- ---------------------------------------------------------------------------

data AugDGA = AugDGA
  { dgaName  :: !String
  , dgaGens  :: ![(String, Int)]          -- ^ (label, internal degree >= 1)
  , dgaMul   :: !(Int -> Int -> [(Int, Integer)])  -- ^ a * b in A_bar
  , dgaDiff  :: !(Int -> [(Int, Integer)])         -- ^ d_A(a) in A_bar (deg - 1)
  }

signOf :: Int -> Integer
signOf k = if even k then 1 else -1

combAddMap :: Map Int Integer -> Map Int Integer -> Map Int Integer
combAddMap a b = M.filter (/= 0) (M.unionWith (+) a b)

combScaleMap :: Integer -> Map Int Integer -> Map Int Integer
combScaleMap 0 _ = M.empty
combScaleMap c m = M.filter (/= 0) (M.map (* c) m)

toMap :: [(Int, Integer)] -> Map Int Integer
toMap = M.filter (/= 0) . M.fromListWith (+)

-- | Verify associativity, d_A^2 = 0, and graded Leibniz rule on `AugDGA`.
verifyDGA :: AugDGA -> Either String ()
verifyDGA dga = do
  let n    = length (dgaGens dga)
      degs = map snd (dgaGens dga)
      mulM i j = toMap (dgaMul dga i j)
      difM i   = toMap (dgaDiff dga i)
      applyDif m = M.foldlWithKey' (\acc k c -> combAddMap acc (combScaleMap c (difM k))) M.empty m
      mulL m j = M.foldlWithKey' (\acc k c -> combAddMap acc (combScaleMap c (mulM k j))) M.empty m
      mulR i m = M.foldlWithKey' (\acc k c -> combAddMap acc (combScaleMap c (mulM i k))) M.empty m
  -- 1. Check degree compatibility and d^2 = 0
  mapM_ (\i -> do
    let di = difM i
    mapM_ (\(k, _) ->
      if degs !! k + 1 /= degs !! i
        then Left (printf "dgaDiff degree mismatch on %d -> %d" i k)
        else pure ()) (M.toList di)
    if M.null (applyDif di) then pure ()
    else Left (printf "d_A^2 /= 0 on generator %d" i)) [0 .. n - 1]
  -- 2. Check product degree and graded Leibniz rule
  mapM_ (\(i, j) -> do
    let pij = mulM i j
    mapM_ (\(k, _) ->
      if degs !! k /= degs !! i + degs !! j
        then Left (printf "dgaMul degree mismatch on %d * %d -> %d" i j k)
        else pure ()) (M.toList pij)
    let lhs = applyDif pij
        rhs = combAddMap (mulL (difM i) j) (combScaleMap (signOf (degs !! i)) (mulR i (difM j)))
    if lhs == rhs then pure ()
    else Left (printf "Leibniz failure on (%d, %d): %s vs %s" i j (show lhs) (show rhs)))
    [ (i, j) | i <- [0 .. n - 1], j <- [0 .. n - 1] ]
  -- 3. Check associativity
  mapM_ (\(i, j, k) -> do
    let lhs = mulL (mulM i j) k
        rhs = mulR i (mulM j k)
    if lhs == rhs then pure ()
    else Left (printf "Associativity failure on (%d,%d,%d)" i j k))
    [ (i, j, k) | i <- [0 .. n - 1], j <- [0 .. n - 1], k <- [0 .. n - 1] ]

-- ---------------------------------------------------------------------------
-- 2. Filtered Bilateral Bar Construction B(Z, A, Z) up to total degree maxDeg
--    Bar filtration p = bar length, internal degree q = sum deg(a_i), total = p + q.
-- ---------------------------------------------------------------------------

bilateralBarCx :: AugDGA -> Int -> FilteredCx
bilateralBarCx dga maxDeg =
  let nGens = length (dgaGens dga)
      degs  = map snd (dgaGens dga)
      names = map fst (dgaGens dga)

      -- Enumerate all tuples [a_1, ..., a_p] with total degree p + sum deg(a_i) <= maxDeg
      enumTuples remTot
        | remTot < 0 = []
        | otherwise  =
            [[]] ++
            [ g : rest
            | g <- [0 .. nGens - 1]
            , let stepCost = 1 + degs !! g
            , stepCost <= remTot
            , rest <- enumTuples (remTot - stepCost)
            ]

      allTuples = enumTuples maxDeg
      indexed   = zip [0 :: Int ..] allTuples
      tupToId   = M.fromList (map (\(i, t) -> (t, i)) indexed)

      fmtTup [] = "[]"
      fmtTup xs = "[" ++ concatMap (\x -> names !! x ++ "|") (init xs) ++ names !! last xs ++ "]"

      fGens =
        [ FiltGen (length t) (sum (map (degs !!) t)) (fmtTup t)
        | (_, t) <- indexed
        ]

      -- Koszul signs: eps_i = sum_{j < i} (|a_j| + 1)
      diffEntriesFor (colId, t) =
        let p = length t
            eps = scanl (\acc a -> acc + (degs !! a) + 1) 0 t
            -- Internal differential d_0 (preserves bar filtration p):
            -- d_0([a_1|...|a_p]) = - sum_{i=0}^{p-1} (-1)^{eps_i} [a_1|...|d_A(a_i)|...|a_p]
            d0Terms =
              [ (rowId, colId, - signOf (eps !! i) * c)
              | i <- [0 .. p - 1]
              , let (pre, a : suf) = splitAt i t
              , (b, c) <- dgaDiff dga a
              , c /= 0
              , Just rowId <- [M.lookup (pre ++ b : suf) tupToId]
              ]
            -- Bar differential d_1 (lowers bar filtration p by 1):
            -- d_1([a_1|...|a_p]) = sum_{i=0}^{p-2} (-1)^{eps_{i+1}} [a_1|...|a_i*a_{i+1}|...|a_p]
            d1Terms =
              [ (rowId, colId, signOf (eps !! (i + 1)) * c)
              | i <- [0 .. p - 2]
              , let (pre, a1 : a2 : suf) = splitAt i t
              , (prodG, c) <- dgaMul dga a1 a2
              , c /= 0
              , Just rowId <- [M.lookup (pre ++ prodG : suf) tupToId]
              ]
        in d0Terms ++ d1Terms

      rawEntries = concatMap diffEntriesFor indexed
      mergedMap  = M.filter (/= 0) $ M.fromListWith (+) [ ((i, j), c) | (i, j, c) <- rawEntries ]
      entries    = [ (i, j, c) | ((i, j), c) <- M.toList mergedMap ]
  in FilteredCx ("Bar(Z, " ++ dgaName dga ++ ", Z)") fGens entries maxDeg

-- ---------------------------------------------------------------------------
-- 3. Canonical DGA benchmarks (including Massey-product non-formal DGA!)
-- ---------------------------------------------------------------------------

-- | Exterior algebra Lambda(e_1) = H_*(S^1): B(Z, Lambda(e_1), Z) ~ C_*(CP^infty)
dgaExteriorS1 :: AugDGA
dgaExteriorS1 = AugDGA
  { dgaName = "Lambda(e_1)"
  , dgaGens = [("e1", 1)]
  , dgaMul  = \_ _ -> []
  , dgaDiff = \_ -> []
  }

-- | Truncated polynomial algebra Z[t]/(t^3) with |t|=2 (Eilenberg-Moore model of CP^2)
dgaTruncPolyCP2 :: AugDGA
dgaTruncPolyCP2 = AugDGA
  { dgaName = "Z[t]/(t^3)"
  , dgaGens = [("t", 2), ("t2", 4)]
  , dgaMul  = \i j -> if i == 0 && j == 0 then [(1, 1)] else []
  , dgaDiff = \_ -> []
  }

-- | Minimal non-formal 8-generator DGA with a NON-ZERO triple Massey product <a, b, c> = [z]:
--   0: a (deg 1), 1: b (deg 1), 2: c (deg 1)
--   3: u = a*b (deg 2), 4: v = b*c (deg 2)
--   5: x (deg 3, d x = u), 6: y (deg 3, d y = v)
--   7: z = x*c (deg 4, d z = 0)
--   All other products = 0 (strictly associative, d_A^2 = 0, graded Leibniz exact!).
--   In Bar(Z, A, Z), the 3-term zig-zag z_tot = [a|b|c] + [x|c] + [a|y] in F_3
--   satisfies d(z_tot) = [z] in F_1, producing an AUTHENTIC Eilenberg-Moore d_2 != 0!
dgaMasseyNonFormal :: AugDGA
dgaMasseyNonFormal = AugDGA
  { dgaName = "A_Massey(<a,b,c>)"
  , dgaGens = [("a", 1), ("b", 1), ("c", 1), ("u", 2), ("v", 2), ("x", 3), ("y", 3), ("z", 4)]
  , dgaMul  = \i j -> case (i, j) of
      (0, 1) -> [(3, 1)]   -- a * b = u
      (1, 2) -> [(4, 1)]   -- b * c = v
      (5, 2) -> [(7, 1)]   -- x * c = z  (triple Massey witness!)
      _      -> []
  , dgaDiff = \i -> case i of
      5 -> [(3, 1)]        -- d(x) = u = a*b
      6 -> [(4, 1)]        -- d(y) = v = b*c
      _ -> []
  }

-- | Focused sub-complex of B(Z, A_Massey, Z) isolating the triple-Massey sector
--   (keeps only words supported on the Massey sub-basis of total deg <= 6 so Lean 4
--   pure `decide` verifies the exact 3-term zig-zag d_2 in milliseconds!).
masseyFocusedBarCx :: FilteredCx
masseyFocusedBarCx =
  -- Basis generators (p, q):
  -- 0: []         (0,0)
  -- 1: [z]        (1,4)  total 5  <-- target of d_2!
  -- 2: [u|c]      (2,3)  total 5
  -- 3: [a|v]      (2,3)  total 5
  -- 4: [x|c]      (2,4)  total 6  <-- zig-zag correction 1
  -- 5: [a|y]      (2,4)  total 6  <-- zig-zag correction 2
  -- 6: [a|b|c]    (3,3)  total 6  <-- source of d_2!
  -- Exact bar+internal differential from Koszul formula:
  -- d([a|b|c]) = [u|c] + [a|v]
  -- d([x|c])   = -[u|c] + [z]
  -- d([a|y])   = -[a|v]
  FilteredCx
    "Bar_Massey(Z, A_Massey, Z) [Massey sector]"
    [ FiltGen 0 0 "[]"
    , FiltGen 1 4 "[z]"
    , FiltGen 2 3 "[u|c]"
    , FiltGen 2 3 "[a|v]"
    , FiltGen 2 4 "[x|c]"
    , FiltGen 2 4 "[a|y]"
    , FiltGen 3 3 "[a|b|c]"
    ]
    [ (2, 6, 1), (3, 6, 1)    -- d([a|b|c]) = [u|c] + [a|v]
    , (2, 4, -1), (1, 4, 1)   -- d([x|c])   = -[u|c] + [z]
    , (3, 5, -1)              -- d([a|y])   = -[a|v]
    ]
    6

-- ---------------------------------------------------------------------------
-- 4. Demo & Lean 4 export
-- ---------------------------------------------------------------------------

printSpec :: SpectralReport -> IO ()
printSpec rep = do
  printf "=== Extension de Kan derivee / Bar bilatere : %s ===\n" (srName rep)
  printf "  Tor^A_* (H_* total) : %s\n"
    (unwords [ "H_" ++ show n ++ "=" ++ s | (n, s) <- srTotalH rep, s /= "0" ])
  mapM_ (\(r, groups, diffs) ->
    if not (null diffs) || r == srMaxPage rep
      then do
        printf "  [Page E_%d] : %s\n" r
          (unwords [ printf "(%d,%d):%s" p q (showPageGroup pg) | ((p, q), pg) <- groups ])
        mapM_ (\d ->
          printf "    -> d_%d : E_%d^(%d,%d) -> E_%d^(%d,%d)  img=%s  (zig-zag |z|=%d)\n"
            (dePage d) (dePage d) (deSrcP d) (deSrcQ d) (dePage d) (deTgtP d) (deTgtQ d)
            (show (deImage d)) (length (filter (/= 0) (zzZ (deWitness d))))) diffs
      else pure ()) (srPages rep)
  putStrLn ""

runBarEMDemo :: Maybe FilePath -> IO ()
runBarEMDemo mCertOut = do
  putStrLn "==========================================================================="
  putStrLn "  SSM-Haskell : Extension de Kan derivee (Bar bilatere & Eilenberg-Moore)"
  putStrLn "===========================================================================\n"
  mapM_ (\d -> either error pure (verifyDGA d)) [dgaExteriorS1, dgaTruncPolyCP2, dgaMasseyNonFormal]
  putStrLn "[OK] Associativite, d_A^2 = 0 et regle de Leibniz graduee verifiees sur les 3 DGA.\n"

  -- 1. Lambda(e_1) -> H_*(CP^infty)
  let fcS1 = bilateralBarCx dgaExteriorS1 8
      !_   = either error id (verifyFilteredCx fcS1)
      repS1 = computeSpectralSequence fcS1 2
  printSpec repS1

  -- 2. Z[t]/(t^3) -> Eilenberg-Moore for CP^2 (d_1([t|t]) = -[t^2])
  let fcCP2 = bilateralBarCx dgaTruncPolyCP2 9
      !_    = either error id (verifyFilteredCx fcCP2)
      repCP2 = computeSpectralSequence fcCP2 3
  printSpec repCP2

  -- 3. Non-formal Massey DGA (full bar up to deg 6 -> d_2 != 0 via 3-term zig-zag!)
  let fcMasseyFull = bilateralBarCx dgaMasseyNonFormal 6
      !_           = either error id (verifyFilteredCx fcMasseyFull)
      repMassey    = computeSpectralSequence fcMasseyFull 3
  printf "=== Bar complet B(Z, A_Massey, Z) (deg <= 6, %d generateurs) ===\n" (length (fcGens fcMasseyFull))
  mapM_ (\(_, _, diffs) ->
    mapM_ (\d ->
      if dePage d >= 2
      then printf "  [DETECTE d_%d!] E_%d^(%d,%d) -> E_%d^(%d,%d)  img=%s  (zig-zag |z|=%d)\n"
             (dePage d) (dePage d) (deSrcP d) (deSrcQ d) (dePage d) (deTgtP d) (deTgtQ d)
             (show (deImage d)) (length (filter (/= 0) (zzZ (deWitness d))))
      else pure ()) diffs) (srPages repMassey)
  putStrLn ""

  -- 4. Focused Massey sector for fast pure-kernel Lean 4 certification
  let !_ = either error id (verifyFilteredCx masseyFocusedBarCx)
      repMF = computeSpectralSequence masseyFocusedBarCx 3
  printSpec repMF

  case mCertOut of
    Nothing -> pure ()
    Just fp -> do
      let allW rep = [ deWitness d | (_, _, ds) <- srPages rep, d <- ds ]
          body = unlines
            [ "/-"
            , "  EffectiveHomology.Certificates.CertBarEM"
            , "  Certificats noyau pur Lean 4 (decide) de l'extension de Kan derivee"
            , "  (Bar bilatere / Eilenberg-Moore) : d_1 sur Z[t]/(t^3) et d_2 de Massey"
            , "  par zig-zag authentique a 3 termes [a|b|c] + [x|c] + [a|y]."
            , "  0 sorry, 0 axiom, 0 native_decide."
            , "-/"
            , "import EffectiveHomology.FilteredSpectral"
            , ""
            , "namespace EffectiveHomology.Certificates.CertBarEM"
            , "open EffectiveHomology.FilteredSpectral"
            , ""
            , renderFilteredSpectralLean "bar_cp2_trunc" fcCP2 (allW repCP2)
            , renderFilteredSpectralLean "bar_massey_d2" masseyFocusedBarCx (allW repMF)
            , "end EffectiveHomology.Certificates.CertBarEM"
            ]
      writeFile fp body
      printf "[CERT] Certificat Lean 4 Bar/EM ecrit dans %s\n" fp
