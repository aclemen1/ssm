{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TypeApplications #-}

module Main (main) where

import Data.Map.Strict qualified as M
import GHC.Clock (getMonotonicTime)
import SSM.AHSS
import SSM.BarEM
import SSM.Cartan
import SSM.CartanTower
import SSM.Certificate
import SSM.Chain (Gen (..), ZLoc, basisOf, homologyOf, identityReduction, morseReduceEffective, redBot, redF)
import SSM.EMSpaces (AbSimplicialGroup (..), attachMooreToCP, changC4, cocycleToTwistingOperator, cpSpace, emCompressed, mkEMOracle, rpTruncated)
import SSM.GemmEff
import SSM.HigherGroupAnomaly
import SSM.LambdaAlgebra
import SSM.MonadStack
import SSM.MotivicLambda
import SSM.Postnikov
import SSM.ProofHandler (runProofTraces)
import SSM.QuillenPlus
import SSM.SNF
import SSM.Simplicial
import SSM.SpecSeqDSL (runSpecSeqDSLDemo)
import SSM.UniversalDiscoveries
import SSM.UniversalInstances
import SSM.Whitehead
import System.Environment (getArgs)
import System.IO (BufferMode (LineBuffering), hSetBuffering, stdout)
import Text.Printf (printf)

check :: String -> [(Int, HomologyResult)] -> [(Int, String)] -> IO ()
check label res expected =
  mapM_
    (\(k, expStr) ->
       case lookup k res of
         Just got | showHomology got == expStr -> pure ()
         Just got -> error (label ++ ": pi_" ++ show k ++ " expected " ++ expStr ++ ", got " ++ showHomology got)
         Nothing  -> error (label ++ ": missing pi_" ++ show k))
    expected

runCase :: String -> SimplicialSet -> Int -> Int -> Maybe Int -> [(Int, String)] -> IO Double
runCase label space minK maxK pLoc expected = do
  t0 <- getMonotonicTime
  res <- whiteheadTower space minK maxK pLoc True
  t1 <- getMonotonicTime
  let dt = t1 - t0
  check label res expected
  printf "  [OK] %s in %.4fs\n\n" label dt
  pure dt

runCaseCert
  :: String -> String -> FilePath
  -> SimplicialSet -> Int -> Int -> Maybe Int -> [(Int, String)] -> IO ()
runCaseCert label declName outPath space minK maxK pLoc expected = do
  t0 <- getMonotonicTime
  (res, cert) <- whiteheadTowerWithCert space minK maxK pLoc True
  t1 <- getMonotonicTime
  check label res expected
  writeFile outPath (renderLeanCertificate declName cert)
  printf "  [OK+CERT] %s in %.4fs -> %s\n\n" label (t1 - t0) outPath

inspectSpace :: SimplicialSet -> Int -> IO ()
inspectSpace sp maxDeg = do
  let nChecks = verifySimplicialIdentities sp maxDeg
      cx      = ssChainCx @Int sp
      dims    = [ length (basisOf cx q) | q <- [0 .. maxDeg] ]
      homs    = [ (q, showHomology (fst (homologyOf cx q))) | q <- [0 .. maxDeg] ]
  printf "=== Espace %s : %d identites simpliciales OK ===\n" (ssName sp) nChecks
  printf "  simplexes (0..%d) : %s\n" maxDeg (show dims)
  printf "  H_* (0..%d)       : %s\n\n" maxDeg
    (unwords [ "H_" ++ show q ++ "=" ++ s | (q, s) <- homs, s /= "0" ])

parseFlags :: [String] -> (Maybe Int, Maybe FilePath)
parseFlags = go Nothing Nothing
  where
    go p c [] = (p, c)
    go _ c ("--p-local":pStr:rest) = go (Just (read pStr)) c rest
    go p _ ("--cert":fp:rest)      = go p (Just fp) rest
    go _ _ (flag:_)                = error ("Unknown flag: " ++ flag)

runCustom :: SimplicialSet -> Int -> Int -> [String] -> String -> IO ()
runCustom sp minK maxK flags baseDeclName = do
  let (mPLoc, mCert) = parseFlags flags
      declName = case mPLoc of
        Nothing -> baseDeclName
        Just p  -> baseDeclName ++ "_" ++ show p ++ "loc"
  t0 <- getMonotonicTime
  (res, cert) <- whiteheadTowerWithCert sp minK maxK mPLoc True
  t1 <- getMonotonicTime
  printf "  [DONE] %s (%d..%d) in %.4fs\n" (ssName sp) minK maxK (t1 - t0)
  case mCert of
    Just fp -> do
      writeFile fp (renderLeanCertificate declName cert)
      printf "  [CERT] Lean 4 certificate written to %s (%d stages)\n" fp (length res)
    Nothing -> pure ()

usage :: IO ()
usage = putStr $ unlines
  [ "SSM-Haskell -- Serre-Schoen Machine (automatic Whitehead tower + Lean 4 certificates)"
  , ""
  , "Usage:"
  , "  ssm-hs sphere <n> <max_k> [--p-local <p>] [--cert <out.lean>]"
  , "  ssm-hs moore <m> <n> <max_k> [--p-local <p>] [--cert <out.lean>]"
  , "  ssm-hs cp <k> <max_k> [--p-local <p>] [--cert <out.lean>]"
  , "  ssm-hs bench     -- 5 standard sphere benchmarks"
  , "  ssm-hs push      -- higher stems (S^5 -> Z/24, S^3 5-loc -> Z/5, S^3 3-loc, Moore)"
  , "  ssm-hs spaces    -- non-sphere spaces: M(Z/2,2..4), M(Z/3,2), M(Z/4,2), CP^2"
  , "  ssm-hs cartan        -- Cartan p-local Morse compression report (Z vs Z_(p) vs GEMM)"
  , "  ssm-hs cartan-einfty -- E_infty Adem-coupled Cartan tower past 6p-6 (p=3,5,7)"
  , "  ssm-hs postnikov [--cert <out.lean>] -- Serre SS (d_2..d_6) & Postnikov towers P_3..P_5"
  , "  ssm-hs bar-em [--cert <out.lean>]    -- Derived Kan / Bilateral Bar & Eilenberg-Moore SS"
  , "  ssm-hs ahss [--cert <out.lean>]      -- Spin Bordism AHSS (d_2 = Sq^2, d_3 = eta^2)"
  , "  ssm-hs quillen-plus                  -- Quillen +, Fox calculus on A_5 & GL_3(F_2)"
  , "  ssm-hs higher-groups [--cert <out>]  -- 2-group & 3-group Spin anomalies (Postnikov+AHSS)"
  , "  ssm-hs unified-bench -- re-run all core SSM benchmarks inside FullStackM + FreeEff"
  , "  ssm-hs universal-instances -- run all 4 non-abelian instances (Groups/Dehn, Konig, Metric, Grobner)"
  , "  ssm-hs certs     -- regenerate all 8 Lean 4 certificates in ../lean/"
  ]

main :: IO ()
main = do
  hSetBuffering stdout LineBuffering
  args <- getArgs
  case args of
    ["--help"] -> usage
    ["-h"]     -> usage
    ("sphere":nStr:kStr:flags) ->
      let n = read nStr; maxK = read kStr
      in runCustom (sphere n) n maxK flags ("cert_S" ++ show n ++ "_" ++ show maxK)
    ("moore":mStr:nStr:kStr:flags) ->
      let m = read mStr; n = read nStr; maxK = read kStr
      in runCustom (mooreSpace m n) n maxK flags ("cert_Moore_" ++ show m ++ "_" ++ show n ++ "_" ++ show maxK)
    ("cp":kStr:maxStr:flags) ->
      let k = read kStr; maxK = read maxStr
      in runCustom (cpSpace k) 2 maxK flags ("cert_CP" ++ show k ++ "_" ++ show maxK)
    ("susp-cp":kStr:sStr:maxStr:flags) ->
      let k = read kStr; s = read sStr; maxK = read maxStr
          sp = iterate suspend (cpSpace k) !! s
      in do
        inspectSpace sp (2 * k + s)
        runCustom sp (2 + s) maxK flags ("cert_S" ++ show s ++ "CP" ++ show k ++ "_" ++ show maxK)
    ("cp-moore":kStr:mStr:sStr:maxStr:flags) ->
      let k = read kStr; m = read mStr; s = read sStr; maxK = read maxStr
          sp = iterate suspend (attachMooreToCP k m) !! s
      in do
        inspectSpace sp (2 * k + s)
        runCustom sp (2 + s) maxK flags ("cert_S" ++ show s ++ "CP" ++ show k ++ "m" ++ show m ++ "_" ++ show maxK)
    ("rp-trunc":aStr:bStr:sStr:maxStr:flags) ->
      let a = read aStr; b = read bStr; s = read sStr; maxK = read maxStr
          sp = iterate suspend (rpTruncated a b) !! s
      in do
        inspectSpace sp (b + s)
        runCustom sp (a + 1 + s) maxK flags ("cert_S" ++ show s ++ "RP" ++ show b ++ "_" ++ show a ++ "_" ++ show maxK)
    ("lambda":rest) -> do
      let (maxStem, maxS) = case rest of
            [kStr, sStr] -> (read kStr, read sStr)
            [kStr]       -> (read kStr, 10)
            _            -> (16, 10)
      _ <- verifyLambdaAxioms (min 14 maxStem)
      curtisExactReport maxStem maxS
      pure ()
    ("motivic":rest) -> do
      let (maxStem, maxS) = case rest of
            [kStr, sStr] -> (read kStr, read sStr)
            [kStr]       -> (read kStr, 10)
            _            -> (16, 10)
      motivicReport maxStem maxS
      pure ()
    ["cartan-tower"] -> do
      verifyCartanModels
      (_, cert3) <- cartanWhiteheadS3 3 11
      writeFile "../lean/EffectiveHomology/Certificates/CertS3_3loc_11_Cartan.lean"
        (renderLeanCertificate "cert_S3_3loc_11_Cartan" cert3)
      (_, cert5) <- cartanWhiteheadS3 5 18
      writeFile "../lean/EffectiveHomology/Certificates/CertS3_5loc_18_Cartan.lean"
        (renderLeanCertificate "cert_S3_5loc_18_Cartan" cert5)
      (_, cert7) <- cartanWhiteheadS3 7 26
      writeFile "../lean/EffectiveHomology/Certificates/CertS3_7loc_26_Cartan.lean"
        (renderLeanCertificate "cert_S3_7loc_26_Cartan" cert7)
      pure ()
    ("cartan-s3":pStr:kStr:flags) ->
      let p = read pStr; maxK = read kStr
          (_, mCert) = parseFlags flags
      in do
        (_, cert) <- cartanWhiteheadS3 p maxK
        case mCert of
          Just fp -> writeFile fp (renderLeanCertificate ("cert_S3_" ++ show p ++ "loc_" ++ show maxK ++ "_Cartan") cert)
          Nothing -> pure ()
    ["check-fk"] -> do
      let showF1 k m = do
            let sp = attachMooreToCP k m
                red0 = identityReduction (ssChainCx @Int sp)
                (hom, _) = homologyOf (redBot red0) 2
                s = head (homSummands hom)
                oracle = mkEMOracle @Int True
                basisM = basisOf (redBot red0) 2
                idxOf = M.fromList (zip basisM [0 :: Int ..])
                cocMap = M.fromList (zip [0 :: Int ..] (summandCocycle s))
                tau g =
                  M.foldlWithKey'
                    (\acc g0 c -> acc + c * (cocMap M.! (idxOf M.! g0)))
                    0 (redF red0 2 (GSimplex g)) `mod` m
                maxQ = 2 * k + 2
                (fGrp, redF0) = emCompressed oracle m 1 (maxQ + 1)
                tw = cocycleToTwistingOperator sp 2 m tau
                eSp = twistedCartesianProduct sp fGrp tw "F"
                redE = ezTwistedReduction sp (abSS fGrp) red0 redF0 eSp
                cx = redBot redE
            printf "F_{%d,%d}: %s\n" k m
              (unwords [ "H_" ++ show q ++ "=" ++ showHomology (fst (homologyOf cx q)) | q <- [2 .. maxQ] ])
      mapM_ (showF1 1) [2, 3, 4, 5]
      mapM_ (showF1 2) [2, 3, 4, 5]
      mapM_ (showF1 3) [2, 3, 4, 5]
    ["chang"] -> do
      -- 1. Calibration Jin & Zhu (2024, arXiv:2402.11226)
      let c5eta  = suspend (cpSpace 2)
          c4_1   = changC4 1
          c5_1   = suspend c4_1
          scp3   = suspend (cpSpace 3)
          cp3m3  = attachMooreToCP 3 3
          scp3m3 = suspend cp3m3
      inspectSpace c5eta 6
      inspectSpace c4_1  5
      inspectSpace c5_1  6
      inspectSpace scp3  7
      inspectSpace cp3m3 7
      inspectSpace scp3m3 8

      -- Calibration Jin-Zhu (2024) Table 1 & Table 2:
      _ <- runCase "C_5^eta = Sigma(CP^2) 2-local (3..7) [Jin-Zhu 2024]" c5eta 3 7 (Just 2)
             [(3, "Z"), (4, "0"), (5, "Z"), (6, "Z/2"), (7, "Z")]
      _ <- runCase "C_5^1 = M(Z/2,3) cup eta e^5 2-local (3..6) [Jin-Zhu 2024]" c5_1 3 6 (Just 2)
             [(3, "Z/2"), (4, "0"), (5, "Z/2 + Z"), (6, "Z/2 + Z/4")]

      -- Controle 3-local: Sigma(CP^2) =~_(3) S^3 v S^5
      _ <- runCase "C_5^eta = Sigma(CP^2) 3-local (3..9)" c5eta 3 9 (Just 3) []
      pure ()

    ["voieb"] -> do
      let dir = "../lean/EffectiveHomology/Certificates/"
      -- 1. Controle Hilton-Milnor sur S^2 v S^2 (4 simplexes)
      let s2v2 = wedge (sphere 2) (sphere 2)
      inspectSpace s2v2 4
      runCaseCert "S^2 v S^2 (2..4)" "cert_S2vS2_2_4" (dir ++ "CertS2vS2.lean")
        s2v2 2 4 Nothing [(2, "Z + Z"), (3, "Z + Z + Z"), (4, "Z/2 + Z/2 + Z/2 + Z + Z")]

      -- 2. Espaces de Moore a exposants superieurs p^r (r >= 2)
      runCaseCert "Moore M(Z/4,3) 2-local (3..6)" "cert_Moore_4_3_2loc" (dir ++ "CertMoore43_2loc.lean")
        (mooreSpace 4 3) 3 6 (Just 2) []
      runCaseCert "Moore M(Z/9,2) 3-local (2..4)" "cert_Moore_9_2_3loc" (dir ++ "CertMoore92_3loc.lean")
        (mooreSpace 9 2) 2 4 (Just 3) []

      -- 3. Complexes cellulaires mixtes non tabules (bouquets Moore v Sphere & Moore v Moore)
      let m22vs2 = wedge (mooreSpace 2 2) (sphere 2)
      inspectSpace m22vs2 4
      runCaseCert "M(Z/2,2) v S^2 (2..4)" "cert_M22vS2_2_4" (dir ++ "CertM22vS2.lean")
        m22vs2 2 4 Nothing []

      let m32vs2 = wedge (mooreSpace 3 2) (sphere 2)
      inspectSpace m32vs2 4
      runCaseCert "M(Z/3,2) v S^2 3-local (2..5)" "cert_M32vS2_3loc" (dir ++ "CertM32vS2_3loc.lean")
        m32vs2 2 5 (Just 3) []

      let m33vs3 = wedge (mooreSpace 3 3) (sphere 3)
      inspectSpace m33vs3 5
      runCaseCert "M(Z/3,3) v S^3 3-local (3..6)" "cert_M33vS3_3loc" (dir ++ "CertM33vS3_3loc.lean")
        m33vs3 3 6 (Just 3) []

      let m22vm23 = wedge (mooreSpace 2 2) (mooreSpace 2 3)
      inspectSpace m22vm23 5
      runCaseCert "M(Z/2,2) v M(Z/2,3) (2..4)" "cert_M22vM23_2_4" (dir ++ "CertM22vM23.lean")
        m22vm23 2 4 Nothing []

      -- 4. CP^3 (extrait de K(Z, 2))
      let cp3 = cpSpace 3
      inspectSpace cp3 6
      runCaseCert "CP^3 (2..7)" "cert_CP3_2_7" (dir ++ "CertCP3.lean")
        cp3 2 7 Nothing [(2, "Z"), (3, "0"), (4, "0"), (5, "0"), (6, "0"), (7, "Z")]

    ["end2end"] -> do
      let dir = "../lean/EffectiveHomology/Certificates/"
      (_, eeS2) <- whiteheadTowerEndToEnd (sphere 2) "sphere 2" 2 5
      writeFile (dir ++ "EndToEndS2.lean") (renderEndToEndCertificate "S2" eeS2)
      (_, eeS3) <- whiteheadTowerEndToEnd (sphere 3) "sphere 3" 3 5
      writeFile (dir ++ "EndToEndS3.lean") (renderEndToEndCertificate "S3" eeS3)
      (_, eeS4) <- whiteheadTowerEndToEnd (sphere 4) "sphere 4" 4 6
      writeFile (dir ++ "EndToEndS4.lean") (renderEndToEndCertificate "S4" eeS4)
      (_, eeS5) <- whiteheadTowerEndToEnd (sphere 5) "sphere 5" 5 7
      writeFile (dir ++ "EndToEndS5.lean") (renderEndToEndCertificate "S5" eeS5)
      printf "  [END2END] Generated EndToEndS2, EndToEndS3, EndToEndS4, EndToEndS5!\n"

    ["end2end-extra"] -> do
      let dir = "../lean/EffectiveHomology/Certificates/"
      (_, eeM22) <- whiteheadTowerEndToEnd (mooreSpace 2 2) "mooreSpace 2 2" 2 3
      writeFile (dir ++ "EndToEndMoore22.lean") (renderEndToEndCertificate "Moore22" eeM22)
      (_, eeCP2) <- whiteheadTowerEndToEnd (cpSpace 2) "cpSpace" 2 6
      writeFile (dir ++ "EndToEndCP2.lean") (renderEndToEndCertificate "CP2" eeCP2)
      (_, eeC511) <- whiteheadTowerEndToEnd (rpTruncated 2 6) "rpTruncated 2 6" 3 4
      writeFile (dir ++ "EndToEndC5_1_1.lean") (renderEndToEndCertificate "C5_1_1" eeC511)
      printf "  [END2END-EXTRA] Generated EndToEndMoore22 (2..3), EndToEndCP2 (2..6), EndToEndC5_1_1 (3..4)!\n"

    ["certs"] -> do
      let dir = "../lean/EffectiveHomology/Certificates/"
      runCaseCert "S^2 (2..6)" "cert_S2_2_6" (dir ++ "CertS2.lean")
        (sphere 2) 2 6 Nothing [(2, "Z"), (3, "Z"), (4, "Z/2"), (5, "Z/2"), (6, "Z/12")]
      runCaseCert "S^3 (3..6)" "cert_S3_3_6" (dir ++ "CertS3.lean")
        (sphere 3) 3 6 Nothing [(3, "Z"), (4, "Z/2"), (5, "Z/2"), (6, "Z/12")]
      runCaseCert "S^4 (4..7)" "cert_S4_4_7" (dir ++ "CertS4.lean")
        (sphere 4) 4 7 Nothing [(4, "Z"), (5, "Z/2"), (6, "Z/2"), (7, "Z/12 + Z")]
      runCaseCert "S^5 (5..8)" "cert_S5_5_8" (dir ++ "CertS5.lean")
        (sphere 5) 5 8 Nothing [(5, "Z"), (6, "Z/2"), (7, "Z/2"), (8, "Z/24")]
      runCaseCert "S^3 3-local (3..9)" "cert_S3_3loc_3_9" (dir ++ "CertS3_3loc.lean")
        (sphere 3) 3 9 (Just 3) [(3, "Z"), (4, "0"), (5, "0"), (6, "Z/3"), (7, "0"), (8, "0"), (9, "Z/3")]
      runCaseCert "S^3 5-local (3..10)" "cert_S3_5loc_3_10" (dir ++ "CertS3_5loc.lean")
        (sphere 3) 3 10 (Just 5) [(3, "Z"), (4, "0"), (5, "0"), (6, "0"), (7, "0"), (8, "0"), (9, "0"), (10, "Z/5")]
      runCaseCert "Moore M(Z/2,2) (2..5)" "cert_Moore_2_2" (dir ++ "CertMoore22.lean")
        (mooreSpace 2 2) 2 5 Nothing [(2, "Z/2"), (3, "Z/4"), (4, "Z/4"), (5, "Z/2 + Z/2 + Z/2")]
      let cp2 = cpSpace 2
      runCaseCert "CP^2 (2..8)" "cert_CP2_2_8" (dir ++ "CertCP2.lean")
        cp2 2 8 Nothing [(2, "Z"), (3, "0"), (4, "0"), (5, "Z"), (6, "Z/2"), (7, "Z/2"), (8, "Z/24")]

    ["spaces"] -> do
      let m22 = mooreSpace 2 2
          m23 = mooreSpace 2 3
          m32 = mooreSpace 3 2
          m42 = mooreSpace 4 2
          cp2 = cpSpace 2
      inspectSpace m22 4
      inspectSpace m32 4
      inspectSpace m42 4
      inspectSpace cp2 5

      _ <- runCase "Moore M(Z/2,2) (2..5)" m22 2 5 Nothing
             [(2, "Z/2"), (3, "Z/4"), (4, "Z/4"), (5, "Z/2 + Z/2 + Z/2")]
      _ <- runCase "Moore M(Z/2,3) (3..6)" m23 3 6 Nothing
             [(3, "Z/2"), (4, "Z/2"), (5, "Z/4"), (6, "Z/2 + Z/4")]
      _ <- runCase "Moore M(Z/2,4) (4..7)" (mooreSpace 2 4) 4 7 Nothing
             [(4, "Z/2"), (5, "Z/2"), (6, "Z/4"), (7, "Z/2 + Z/4")]
      _ <- runCase "Moore M(Z/3,2) (2..6)" m32 2 6 Nothing
             [(2, "Z/3"), (3, "Z/3"), (4, "0"), (5, "Z/9"), (6, "Z/3 + Z/3 + Z/3")]
      _ <- runCase "Moore M(Z/4,2) (2..5)" m42 2 5 Nothing
             [(2, "Z/4"), (3, "Z/8"), (4, "Z/2 + Z/2"), (5, "Z/2 + Z/2 + Z/2 + Z/4")]
      _ <- runCase "CP^2 (2..7)" cp2 2 7 Nothing
             [(2, "Z"), (3, "0"), (4, "0"), (5, "Z"), (6, "Z/2"), (7, "Z/2")]
      pure ()

    ["cartan"] -> do
      verifyCartanBarMatchesWbar 2 6
      verifyCartanBarMatchesWbar 3 6
      cartanReport 3 0 3 10
      cartanReport 3 3 2 7
      cartanReport 3 3 3 8
      cartanReport 3 3 4 9
      cartanReport 3 3 5 10
      let cb32 = cartanBarComplex @(ZLoc 3) 3
          red32 = morseReduceEffective cb32 12
          rawD = [ length (basisOf cb32 q) | q <- [0 .. 12] ]
          locD = [ length (basisOf (redBot red32) q) | q <- [0 .. 12] ]
          homs = [ (q, showHomology (fst (homologyOf (redBot red32) q))) | q <- [0 .. 10] ]
      printf "=== Modele algebrique CartanBar(Z/3, 2) (deg 0..12, zero simplexe !) ===\n"
      printf "  dims bar brut        : %s (total = %d)\n" (show rawD) (sum rawD)
      printf "  dims Cartan 3-local  : %s (total = %d)\n" (show locD) (sum locD)
      printf "  H_* (deg 0..10)      : %s\n\n"
        (unwords [ "H_" ++ show q ++ "=" ++ s | (q, s) <- homs, s /= "0" ])
      pure ()

    ["push"] -> do
      _ <- runCase "S^5 entier (5..8)" (sphere 5) 5 8 Nothing
             [(5, "Z"), (6, "Z/2"), (7, "Z/2"), (8, "Z/24")]
      _ <- runCase "S^3 5-local (3..10)" (sphere 3) 3 10 (Just 5)
             [(3, "Z"), (4, "0"), (5, "0"), (6, "0"), (7, "0"), (8, "0"), (9, "0"), (10, "Z/5")]
      _ <- runCase "Moore M(Z/2,2) (2..5)" (mooreSpace 2 2) 2 5 Nothing
             [(2, "Z/2"), (3, "Z/4"), (4, "Z/4"), (5, "Z/2 + Z/2 + Z/2")]
      _ <- runCase "S^3 3-local (3..9)" (sphere 3) 3 9 (Just 3)
             [(3, "Z"), (4, "0"), (5, "0"), (6, "Z/3"), (7, "0"), (8, "0"), (9, "Z/3")]
      pure ()

    ["postnikov"] ->
      runPostnikovDemo Nothing
    ["postnikov", "--cert", fp] ->
      runPostnikovDemo (Just fp)
    ["bar-em"] ->
      runBarEMDemo Nothing
    ["bar-em", "--cert", fp] ->
      runBarEMDemo (Just fp)
    ["ahss"] ->
      runAHSSDemo Nothing
    ["ahss", "--cert", fp] ->
      runAHSSDemo (Just fp)
    ["quillen-plus"] ->
      runQuillenPlusDemo
    ["cartan-einfty"] -> do
      _ <- cartanWhiteheadS3EInfty 3 14
      _ <- cartanWhiteheadS3EInfty 5 26
      _ <- cartanWhiteheadS3EInfty 7 38
      _ <- cartanWhiteheadS3EInfty 11 62
      _ <- cartanWhiteheadS3EInfty 13 74
      pure ()
    ["higher-groups"] ->
      runHigherGroupDemo Nothing
    ["higher-groups", "--cert", fp] ->
      runHigherGroupDemo (Just fp)
    ["unified-bench"] ->
      runUnifiedBench
    ["universal-instances"] ->
      runUniversalInstances
    ["discover-nonab"] ->
      runNonAbDiscoveries Nothing
    ["discover-nonab", "--cert", fp] ->
      runNonAbDiscoveries (Just fp)
    ["stillman-mckinsey"] ->
      runStillmanAndMcKinsey Nothing
    ["stillman-mckinsey", "--cert", fp] ->
      runStillmanAndMcKinsey (Just fp)
    ["gemm-prose"] ->
      runGemmProseSuite
    ["specseq-dsl"] ->
      runSpecSeqDSLDemo
    ["proof-traces", outJson] ->
      runProofTraces outJson Nothing
    ["proof-traces", outJson, outMd] ->
      runProofTraces outJson (Just outMd)
    ["thesis-bridge"] -> do
      putStrLn "======================================================================"
      putStrLn "BRIDGE TO ALAIN CLEMENT'S 2002 PHD THESIS (Appendix C & Odd Primes)"
      putStrLn "Integral Homology H_*(K(Z/p^s, 2); Z) via Zero-Simplex CartanBar"
      putStrLn "======================================================================"
      mapM_ (\(lbl, m, maxD) -> do
        let cb  = cartanBarComplex @Int m
            red = morseReduceEffective cb (maxD + 1)
            bot = redBot red
            hs  = [ (q, showHomology (fst (homologyOf bot q))) | q <- [1 .. maxD] ]
        printf "\n  * %s (deg 1..%d, Morse dims=%s):\n"
               lbl maxD (show [ length (basisOf bot q) | q <- [0 .. maxD + 1] ])
        printf "      %s\n" (unwords [ "H_" ++ show q ++ "=" ++ s | (q, s) <- hs, s /= "0" ])
        ) [ ("K(Z/2, 2) [Thesis App. C]",   2, 8)
          , ("K(Z/4, 2) [Thesis App. C]",   4, 8)
          , ("K(Z/3, 2) [Odd-prime ext.]",  3, 8)
          , ("K(Z/9, 2) [Odd-prime ext.]",  9, 7)
          , ("K(Z/5, 2) [Odd-prime ext.]",  5, 10)
          ]
      putStrLn ""

    ["bench"] -> runBench
    []        -> runBench
    _         -> usage
  where
    runBench = do
      t0 <- getMonotonicTime
      _ <- runCase "S^2 (2..6)" (sphere 2) 2 6 Nothing
             [(2, "Z"), (3, "Z"), (4, "Z/2"), (5, "Z/2"), (6, "Z/12")]
      _ <- runCase "S^3 entier (3..6)" (sphere 3) 3 6 Nothing
             [(3, "Z"), (4, "Z/2"), (5, "Z/2"), (6, "Z/12")]
      _ <- runCase "S^3 3-local (3..7)" (sphere 3) 3 7 (Just 3)
             [(3, "Z"), (4, "0"), (5, "0"), (6, "Z/3"), (7, "0")]
      _ <- runCase "S^3 2-local (3..7)" (sphere 3) 3 7 (Just 2)
             [(3, "Z"), (4, "Z/2"), (5, "Z/2"), (6, "Z/4"), (7, "Z/2")]
      _ <- runCase "S^4 entier (4..7)" (sphere 4) 4 7 Nothing
             [(4, "Z"), (5, "Z/2"), (6, "Z/2"), (7, "Z/12 + Z")]
      t1 <- getMonotonicTime
      printf "TOTAL BENCH HASKELL : %.4fs\n" (t1 - t0)
