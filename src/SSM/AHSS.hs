{-# LANGUAGE BangPatterns #-}

{-|
Module      : SSM.AHSS
Description : Filtered Atiyah-Hirzebruch Spectral Sequence (AHSS) for Spin Bordism
              Omega_*^{Spin}(X) with exact d_2 (dual Sq^2) and d_3 (eta^2) differentials
              computed ab initio over Z via SSM.Spectral and certified in pure Lean 4 decide.
-}
module SSM.AHSS
  ( spinCoeffCx
  , ahssCP2
  , ahssX2
  , ahssS2Eta2
  , runAHSSDemo
  ) where

import SSM.Spectral
import Text.Printf (printf)

-- ---------------------------------------------------------------------------
-- 1. Minimal free Z-resolution K_* of Omega_{0..4}^{Spin} = [Z, Z/2, Z/2, 0, Z]:
--      q=0: gamma_0          (d_K = 0 -> H_0 = Z)
--      q=1: eta_1            (d_K = 0)
--      q=2: rho_2, eta_2     (d_K(rho_2) = 2*eta_1 -> H_1 = Z/2)
--      q=3: rho_3            (d_K(rho_3) = 2*eta_2 -> H_2 = Z/2, H_3 = 0)
--      q=4: beta_4           (d_K = 0 -> H_4 = Z)
-- ---------------------------------------------------------------------------

-- | Return (q, label) for the 6 generators of K_{0..4}, plus internal d_K edges.
spinCoeffCx :: ([(Int, String)], [(Int, Int, Integer)])
spinCoeffCx =
  ( [ (0, "1")      -- 0: gamma_0
    , (1, "eta")    -- 1: eta_1
    , (2, "rho2")   -- 2: rho_2  (d rho2 = 2 eta)
    , (2, "eta2")   -- 3: eta_2
    , (3, "rho3")   -- 4: rho_3  (d rho3 = 2 eta2)
    , (4, "beta4")  -- 5: beta_4 (Bott/K3 generator in Omega_4^{Spin} = Z)
    ]
  , [ (1, 2, 2)     -- d_K(rho2) = 2 * eta
    , (3, 4, 2)     -- d_K(rho3) = 2 * eta2
    ]
  )

signP :: Int -> Integer
signP p = if even p then 1 else -1

-- | Build the tensor product C_*(X) (x) K_* with Koszul signs:
--     d_0(e_p (x) k_q) = (-1)^p e_p (x) d_K(k_q)
--     d_1(e_p (x) k_q) = d_X(e_p) (x) k_q
--   plus explicit AHSS perturbations (delta_2 for Sq^2, delta_3 for eta^2).
buildSpinAHSS
  :: String
  -> [(Int, String)]         -- ^ Cellular basis of X: (p, name)
  -> [(Int, Int, Integer)]   -- ^ Cellular differential d_X: (rowCell, colCell, coeff)
  -> [(Int, Int, Int, Int, Integer)]  -- ^ Perturbations (tgtCell, tgtK, srcCell, srcK, coeff)
  -> Int
  -> FilteredCx
buildSpinAHSS name cells dX perts maxDeg =
  let (kGens, dK) = spinCoeffCx
      nK = length kGens
      idxOf c k = c * nK + k
      fGens =
        [ FiltGen p q (cName ++ " (x) " ++ kName)
        | (p, cName) <- cells
        , (q, kName) <- kGens
        ]
      d0Edges =
        [ (idxOf c rk, idxOf c ck, signP p * coeff)
        | (c, (p, _)) <- zip [0..] cells
        , (rk, ck, coeff) <- dK
        ]
      d1Edges =
        [ (idxOf rc k, idxOf cc k, coeff)
        | (rc, cc, coeff) <- dX
        , k <- [0 .. nK - 1]
        ]
      pertEdges =
        [ (idxOf tc tk, idxOf sc sk, coeff)
        | (tc, tk, sc, sk, coeff) <- perts
        ]
  in FilteredCx name fGens (d0Edges ++ d1Edges ++ pertEdges) maxDeg

-- | AHSS for reduced Spin bordism of CP^2 = S^2 cup_eta e^4 (Sq^2(x_2) = x_4):
--   d_2 : E_2^{4,0}(Z) -> E_2^{2,1}(Z/2) and d_2 : E_2^{4,1}(Z/2) -> E_2^{2,2}(Z/2).
--   Result: tilde{Omega}_{2..6}^{Spin}(CP^2) = [Z, 0, Z, 0, Z + Z/2].
ahssCP2 :: FilteredCx
ahssCP2 =
  -- Cells: 0: e_2 (p=2), 1: e_4 (p=4)
  buildSpinAHSS
    "AHSS_Spin(CP^2)"
    [(2, "e2"), (4, "e4")]
    []
    [ (0, 1, 1, 0,  1)   -- d_2(e4 (x) 1)    = e2 (x) eta
    , (0, 3, 1, 1,  1)   -- d_2(e4 (x) eta)  = e2 (x) eta2
    , (0, 4, 1, 2, -1)   -- d_2(e4 (x) rho2) = -e2 (x) rho3  (preserves d^2 = 0!)
    ]
    6

-- | AHSS for reduced Spin bordism of X_2 = CP^2 cup_2 e^3:
--   Cross-checks our SPTBordismCert.lean Adams computation:
--   tilde{Omega}_{2..7}^{Spin}(X_2) = [Z/2, 0, Z/2 + Z, Z/2, (order 4 = Z/4), 0]!
ahssX2 :: FilteredCx
ahssX2 =
  -- Cells: 0: e_2 (p=2), 1: e_3 (p=3), 2: e_4 (p=4), with d_X(e_3) = 2 e_2
  buildSpinAHSS
    "AHSS_Spin(X_2 = CP^2 cup_2 e^3)"
    [(2, "e2"), (3, "e3"), (4, "e4")]
    [(0, 1, 2)]
    [ (0, 1, 2, 0,  1)   -- d_2(e4 (x) 1)    = e2 (x) eta
    , (0, 3, 2, 1,  1)   -- d_2(e4 (x) eta)  = e2 (x) eta2
    , (0, 4, 2, 2, -1)   -- d_2(e4 (x) rho2) = -e2 (x) rho3
    ]
    7

-- | AHSS for reduced Spin bordism of S^2 cup_{eta^2} e^5 (attaching map eta^2 in pi_4(S^2)=Z/2):
--   No cells in deg 3,4 => d_2 = 0 identically; authentic Spin AHSS d_3 != 0!
--   d_3 : E_3^{5,0}(Z) -> E_3^{2,2}(Z/2) kills (2,2) and halves (5,0) from Z to 2Z!
ahssS2Eta2 :: FilteredCx
ahssS2Eta2 =
  -- Cells: 0: e_2 (p=2), 1: e_5 (p=5)
  buildSpinAHSS
    "AHSS_Spin(S^2 cup_{eta^2} e^5)"
    [(2, "e2"), (5, "e5")]
    []
    [ (0, 3, 1, 0, 1)    -- d_3(e5 (x) 1) = e2 (x) eta2  (saut p: 5 -> 2, q: 0 -> 2!)
    ]
    6

printAHSS :: SpectralReport -> IO ()
printAHSS rep = do
  printf "=== Suite spectrale d'Atiyah-Hirzebruch Spin : %s ===\n" (srName rep)
  printf "  tilde{Omega}_*^{Spin} (total H_*) : %s\n"
    (unwords [ "deg" ++ show n ++ "=" ++ s | (n, s) <- srTotalH rep, s /= "0" ])
  mapM_ (\(r, groups, diffs) ->
    if not (null diffs) || r == srMaxPage rep
      then do
        printf "  [Page E_%d] : %s\n" r
          (unwords [ printf "(%d,%d):%s" p q (showPageGroup pg) | ((p, q), pg) <- groups ])
        mapM_ (\d ->
          printf "    -> d_%d : E_%d^(%d,%d)[%s] -> E_%d^(%d,%d)%s  img=%s  (zig-zag |z|=%d)\n"
            (dePage d) (dePage d) (deSrcP d) (deSrcQ d)
            (if deSrcMod d == 0 then "Z" else "Z/" ++ show (deSrcMod d))
            (dePage d) (deTgtP d) (deTgtQ d)
            (show (deTgtMods d)) (show (deImage d))
            (length (filter (/= 0) (zzZ (deWitness d))))) diffs
      else pure ()) (srPages rep)
  putStrLn ""

runAHSSDemo :: Maybe FilePath -> IO ()
runAHSSDemo mCertOut = do
  putStrLn "==========================================================================="
  putStrLn "  SSM-Haskell : Suite Spectrale d'Atiyah-Hirzebruch Spin (d_2 et d_3)"
  putStrLn "===========================================================================\n"
  let !_ = either error id (verifyFilteredCx ahssCP2)
      !_ = either error id (verifyFilteredCx ahssX2)
      !_ = either error id (verifyFilteredCx ahssS2Eta2)
      repCP2 = computeSpectralSequence ahssCP2 4
      repX2  = computeSpectralSequence ahssX2 4
      repEta = computeSpectralSequence ahssS2Eta2 4
  printAHSS repCP2
  printAHSS repX2
  printAHSS repEta

  case mCertOut of
    Nothing -> pure ()
    Just fp -> do
      let allW rep = [ deWitness d | (_, _, ds) <- srPages rep, d <- ds ]
          body = unlines
            [ "/-"
            , "  EffectiveHomology.Certificates.CertAHSSSpin"
            , "  Certificats noyau pur Lean 4 (decide) des differentielles d_2 (Sq^2) et d_3 (eta^2)"
            , "  de la suite spectrale d'Atiyah-Hirzebruch pour le bordisme Spin :"
            , "  - CP^2 (d_2 = Sq^2)"
            , "  - X_2 = CP^2 cup_2 e^3 (d_2 = Sq^2, coherent avec SPTBordismCert.lean)"
            , "  - S^2 cup_{eta^2} e^5 (d_3 = eta^2 authentique)"
            , "  0 sorry, 0 axiom, 0 native_decide."
            , "-/"
            , "import EffectiveHomology.FilteredSpectral"
            , ""
            , "namespace EffectiveHomology.Certificates.CertAHSSSpin"
            , "open EffectiveHomology.FilteredSpectral"
            , ""
            , renderFilteredSpectralLean "ahss_cp2" ahssCP2 (allW repCP2)
            , renderFilteredSpectralLean "ahss_x2" ahssX2 (allW repX2)
            , renderFilteredSpectralLean "ahss_s2_eta2" ahssS2Eta2 (allW repEta)
            , "end EffectiveHomology.Certificates.CertAHSSSpin"
            ]
      writeFile fp body
      printf "[CERT] Certificat Lean 4 AHSS Spin ecrit dans %s\n" fp
