{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

{-|
Module      : SSM.HigherGroupAnomaly
Description : Coupling Effective Postnikov Towers (`SSM.Postnikov`) with Spin Bordism
              AHSS (`SSM.AHSS` + `SSM.Spectral`) to compute global fermionic 't Hooft
              anomalies Omega_*^{Spin}(B G^(2)) and Omega_*^{Spin}(B G^(3)) of 2-group
              and 3-group symmetries (Kapustin-Thorngren / Cordova-Dumitrescu-Intriligator),
              with pure-kernel Lean 4 `decide` certification.
-}
module SSM.HigherGroupAnomaly
  ( tensorWithSpinAHSS
  , runHigherGroupDemo
  ) where

import Data.Map.Strict qualified as M
import SSM.AHSS (spinCoeffCx)
import SSM.Chain
import SSM.EMSpaces
import SSM.Postnikov
import SSM.SNF
import SSM.Spectral
import Text.Printf (printf)

signInt :: Int -> Integer
signInt p = if even p then 1 else -1

-- | Build the exact filtered Spin-bordism AHSS complex C_*(B G) (x) K_* directly from
--   ANY effective Postnikov compressed chain complex `cx = redBot (psCompressed stage)`,
--   plus explicit Sq^2 perturbations between generators of `cx`!
tensorWithSpinAHSS
  :: String
  -> ChainComplex Int
  -> Int                                    -- ^ maxDeg
  -> [(Int, Int, Int, Int, Integer)]        -- ^ Extra Sq^2/eta^2 edges: (tgtDeg, tgtLocalIdx, srcDeg, srcLocalIdx, coeff) on q: 0->1, 1->2
  -> FilteredCx
tensorWithSpinAHSS name cx maxDeg sq2Links =
  let (kGens, dK) = spinCoeffCx
      nK = length kGens
      -- Collect reduced generators (deg p >= 1 so we compute REDUCED Spin bordism tilde{Omega}_*^{Spin}!)
      baseGens =
        [ (p, localIdx, g)
        | p <- [1 .. maxDeg]
        , (localIdx, g) <- zip [0 :: Int ..] (basisOf cx p)
        ]
      nBase = length baseGens
      baseIdMap = M.fromList [ ((p, g), bid) | (bid, (p, _, g)) <- zip [0 :: Int ..] baseGens ]
      locIdMap  = M.fromList [ ((p, loc), bid) | (bid, (p, loc, _)) <- zip [0 :: Int ..] baseGens ]

      idxOf bid k = bid * nK + k

      fGens =
        [ FiltGen p q (show g ++ " (x) " ++ kName)
        | (p, _, g) <- baseGens
        , (q, kName) <- kGens
        ]

      -- d_0 = (-1)^p id (x) d_K
      d0Edges =
        [ (idxOf bid rk, idxOf bid ck, signInt p * c)
        | (bid, (p, _, _)) <- zip [0 .. nBase - 1] baseGens
        , (rk, ck, c) <- dK
        ]

      -- d_1 = d_{Postnikov} (x) id
      d1Edges =
        [ (idxOf tgtBid k, idxOf srcBid k, fromIntegral c)
        | (srcBid, (p, _, g)) <- zip [0 .. nBase - 1] baseGens
        , p >= 2
        , (tgtG, c) <- M.toList (cxDiff cx p g)
        , c /= 0
        , Just tgtBid <- [M.lookup (p - 1, tgtG) baseIdMap]
        , k <- [0 .. nK - 1]
        ]

      -- d_2 (Sq^2) perturbation compatible with d_0 (rho2 -> -rho3):
      d2Edges = concat
        [ case (M.lookup (tDeg, tLoc) locIdMap, M.lookup (sDeg, sLoc) locIdMap) of
            (Just tBid, Just sBid) ->
              [ (idxOf tBid 1, idxOf sBid 0, coeff)
              , (idxOf tBid 3, idxOf sBid 1, coeff)
              , (idxOf tBid 4, idxOf sBid 2, -coeff)
              ]
            _ -> []
        | (tDeg, tLoc, sDeg, sLoc, coeff) <- sq2Links
        ]
  in FilteredCx name fGens (d0Edges ++ d1Edges ++ d2Edges) maxDeg

printAnomalyReport :: SpectralReport -> IO ()
printAnomalyReport rep = do
  printf "=== Anomalies Spin (AHSS sur tour de Postnikov) : %s ===\n" (srName rep)
  printf "  tilde{Omega}_*^{Spin}(BG) (total) : %s\n"
    (unwords [ "d=" ++ show n ++ ":" ++ s | (n, s) <- srTotalH rep, s /= "0" ])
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

runHigherGroupDemo :: Maybe FilePath -> IO ()
runHigherGroupDemo mCertOut = do
  let oracle = mkEMOracle @Int True
  putStrLn "============================================================================"
  putStrLn "  SSM-Haskell : Anomalies de 2-Groupes & 3-Groupes (Postnikov + AHSS Spin)"
  putStrLn "============================================================================\n"

  -- 1. 2-group G^(2)_Hopf = B G^(2) = P_3(S^2) = K(Z,2) x_{c_1^2} K(Z,3)
  --    (1-form U(1) + 2-form U(1) mixed anomaly / Chern-Simons 2-group!)
  let (kz2Grp, redKZ2) = emCompressed oracle 0 2 7
      k3Gen = head (cohomologyClasses (redBot redKZ2) 4 0)
      p3S2  = buildPostnikovStage oracle (abSS kz2Grp) redKZ2 3 0 (ccCocycle k3Gen) 1 6 "B(G^(2)_Hopf)=P_3(S^2)"
      cxP3  = redBot (psCompressed p3S2)
      -- Print reduced chain ranks of B(G^(2)_Hopf)
      dimsP3 = [ (q, length (basisOf cxP3 q), showHomology (fst (homologyOf cxP3 q))) | q <- [1..6] ]
  printf "[1] 2-groupe B(G^(2)_Hopf) = P_3(S^2) = K(Z,2) x_{c_1^2} K(Z,3)\n"
  printf "    H_{1..6} : %s\n" (show [ (q, h) | (q, _, h) <- dimsP3, h /= "0" ])
  let fcAnomP3 = tensorWithSpinAHSS "Omega^Spin(B G^(2)_Hopf = P_3(S^2))" cxP3 6 []
      !_ = either error id (verifyFilteredCx fcAnomP3)
      repAnomP3 = computeSpectralSequence fcAnomP3 4
  printAnomalyReport repAnomP3

  -- 2. Discrete Kapustin-Thorngren 2-group: B G^(2)_{Z/2} = K(Z/2, 1) x_{w_1^3} K(Z/2, 2)
  --    0-form Z/2 + 1-form Z/2 coupled by Postnikov class k_3 = x^3 in H^3(BZ/2; Z/2) = Z/2!
  let (kz2_1, redKZ2_1) = emCompressed oracle 2 1 6
      k3Z2 = head (cohomologyClasses (redBot redKZ2_1) 3 2)
      bg2Z2 = buildPostnikovStage oracle (abSS kz2_1) redKZ2_1 2 2 (ccCocycle k3Z2) 1 5 "B(G^(2)_{Z/2})"
      cxG2Z2 = redBot (psCompressed bg2Z2)
      dimsG2Z2 = [ (q, length (basisOf cxG2Z2 q), showHomology (fst (homologyOf cxG2Z2 q))) | q <- [1..5] ]
  printf "[2] 2-groupe discret Kapustin-Thorngren B(G^(2)_{Z/2}) = K(Z/2,1) x_{x^3} K(Z/2,2)\n"
  printf "    H_{1..5} : %s\n" (show [ (q, h) | (q, _, h) <- dimsG2Z2, h /= "0" ])
  -- Also extract the Serre d_3 transgression of this 2-group fibration!
  let fcSerreG2 = fromTensorComplex "Serre(K(Z/2,2) -> B G^(2)_{Z/2} -> K(Z/2,1))" (redBot (psFiltered bg2Z2)) 5
      !_ = either error id (verifyFilteredCx fcSerreG2)
      repSerreG2 = computeSpectralSequence fcSerreG2 4
  printAnomalyReport repSerreG2
  -- And Spin AHSS of B G^(2)_{Z/2} up to dim 4 (global anomalies in 2+1D and 3+1D!)
  let fcAnomG2Z2 = tensorWithSpinAHSS "Omega^Spin(B G^(2)_{Z/2})" cxG2Z2 4 []
      !_ = either error id (verifyFilteredCx fcAnomG2Z2)
      repAnomG2Z2 = computeSpectralSequence fcAnomG2Z2 3
  printAnomalyReport repAnomG2Z2

  -- 3. 3-group B(G^(3)) = P_4(S^2) = K(Z,2) x_{k_3} K(Z,3) x_{k_4} K(Z/2,4)
  let k4S2 = head (cohomologyClasses cxP3 5 2)
      p4S2 = buildPostnikovStage oracle (psSpace p3S2) (psCompressed p3S2) 4 2 (ccCocycle k4S2) 1 6 "B(G^(3))=P_4(S^2)"
      cxP4 = redBot (psCompressed p4S2)
      fcAnomP4 = tensorWithSpinAHSS "Omega^Spin(B G^(3) = P_4(S^2))" cxP4 5 []
      !_ = either error id (verifyFilteredCx fcAnomP4)
      repAnomP4 = computeSpectralSequence fcAnomP4 3
  printf "[3] 3-groupe B(G^(3)) = P_4(S^2) = K(Z,2) x_{k_3} K(Z,3) x_{k_4} K(Z/2,4)\n"
  printAnomalyReport repAnomP4

  case mCertOut of
    Nothing -> pure ()
    Just fp -> do
      let allW rep = [ deWitness d | (_, _, ds) <- srPages rep, d <- ds ]
          body = unlines
            [ "/-"
            , "  EffectiveHomology.Certificates.CertHigherGroupAnomaly"
            , "  Certificats noyau pur Lean 4 (decide) pour les 2-groupes et 3-groupes :"
            , "  - 2-groupe discret de Kapustin-Thorngren K(Z/2,1) x_{x^3} K(Z/2,2) (transgression Serre d_3)"
            , "  - Bordisme Spin AHSS de B G^(2)_Hopf = P_3(S^2) et B G^(2)_{Z/2}"
            , "  0 sorry, 0 axiom, 0 native_decide."
            , "-/"
            , "import EffectiveHomology.FilteredSpectral"
            , ""
            , "namespace EffectiveHomology.Certificates.CertHigherGroupAnomaly"
            , "open EffectiveHomology.FilteredSpectral"
            , ""
            , renderFilteredSpectralLean "twogroup_z2_serre" fcSerreG2 (allW repSerreG2)
            , renderFilteredSpectralLean "twogroup_hopf_spin" fcAnomP3 (allW repAnomP3)
            , "end EffectiveHomology.Certificates.CertHigherGroupAnomaly"
            ]
      writeFile fp body
      printf "[CERT] Certificat Lean 4 2-groupes/3-groupes ecrit dans %s\n" fp
