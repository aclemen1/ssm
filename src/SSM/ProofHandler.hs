{-# LANGUAGE BangPatterns #-}

{-|
Module      : SSM.ProofHandler
Description : Human-readable multi-zoom drill-down proof handler for SSM Whitehead
              tower computations, built directly on `ComputableCores` (`ProofInsightM`).

Executes live Whitehead tower calculations (`whiteheadTowerWithCert`) and transforms
every stage (Hurewicz extraction, SNF matrices, Eilenberg-MacLane fiber kills via
simplicial W-bar+BPL or Cartan p-local models, Morse compression, Lean 4 certificate
links) into a hierarchical `ProofTrace` exportable to Markdown and JSON.
-}
module SSM.ProofHandler
  ( runProofTraces
  , traceWhiteheadSpace
  ) where

import ComputableCores
import Data.List (intercalate)
import GHC.Clock (getMonotonicTime)
import SSM.Certificate
import SSM.EMSpaces (attachMooreToCP)
import SSM.SNF
import SSM.Simplicial
import SSM.Whitehead

fmtIntList :: Show a => [a] -> String
fmtIntList xs = "[" ++ intercalate ", " (map show xs) ++ "]"

-- | Format the invariant factors of an SNF certificate concisely for Zoom 3 leaves.
fmtSnfSummary :: String -> SNFCertData -> String
fmtSnfSummary name snf =
  let nz = filter (/= 0) (certDiag snf)
  in name ++ " (" ++ show (certRows snf) ++ "x" ++ show (certCols snf)
     ++ "): rang=" ++ show (length nz)
     ++ ", diag=" ++ fmtIntList (certDiag snf)

-- | Build a 3-level drill-down `ProofNode` for one Whitehead stage m.
stageToProofNode
  :: String            -- ^ Space label
  -> Maybe Int         -- ^ p-local mode (Nothing = integral Z)
  -> Maybe String      -- ^ Lean certificate file
  -> (Int -> Maybe String) -- ^ Lean theorem symbol per degree
  -> Int               -- ^ maxK
  -> (Int, HomologyResult, HomologyCertData)
  -> ProofInsightM ()
stageToProofNode spName mPLoc mLeanFile symForDeg maxK (m, hom, hc) = do
  let grpStr = showHomology hom
      dimPrev = hcDimPrev hc
      dimCurr = hcDimCurr hc
      dimNext = hcDimNext hc
      dimZ    = hcDimZ hc
      snfOut  = hcSnfOut hc
      snfIn   = hcSnfIn hc
      matOps  = max 1 (dimPrev * dimCurr + dimCurr * dimNext + dimZ * dimNext)
      -- Estimated ab-initio simplicial cost before Morse / Cartan compression
      abEst   = case mPLoc of
                  Nothing -> matOps * 4
                  Just p  -> matOps * (p * p * 12)
      peakMem = max 1 (dimPrev + dimCurr + dimNext)
      isKill  = m < maxK && not (isZeroHomology hom)
      killDesc =
        if not isKill
        then "Dernier etage ou groupe nul : aucune fibration supplementaire requise."
        else case mPLoc of
          Nothing ->
            "Tuer pi_" ++ show m ++ " = " ++ grpStr
            ++ " par produit cartesien tordu X_{" ++ show m ++ "} x_tau K(" ++ grpStr ++ ", " ++ show (m - 1)
            ++ ") via W-bar + BPL + Eilenberg-Zilber tordu + contraction de Morse."
          Just p ->
            "Tuer pi_" ++ show m ++ " = " ++ grpStr
            ++ " sur Z_(" ++ show p ++ ") via modele elementaire p-local de Cartan K(" ++ grpStr ++ ", " ++ show (m - 1)
            ++ ") + reduction de Morse."

      -- Zoom 3: certified SNF leaf
      leafNode = ProofNode
        { pnId         = spName ++ "_deg" ++ show m ++ "_snf"
        , pnZoom       = ZoomFullCert
        , pnKind       = CertifiedLeaf
        , pnTitle      = "Feuille certifiee SNF en degre " ++ show m
        , pnSummary    = "Verification matricielle exacte U*M*V = D sur les chaines reduites C_"
                         ++ show (m + 1) ++ " -> C_" ++ show m ++ " -> C_" ++ show (m - 1) ++ "."
        , pnDetail     = fmtSnfSummary "d_out" snfOut
                         ++ " ; ker(d_out) dim=" ++ show dimZ
                         ++ " ; " ++ fmtSnfSummary "d_in" snfIn
                         ++ " ; facteurs attendus=" ++ fmtIntList (hcExpectedGroup hc)
        , pnAbCpu      = matOps
        , pnCutCpu     = matOps
        , pnPeakMem    = peakMem
        , pnTrust      = TrustAbInitio
        , pnLeanFile   = mLeanFile
        , pnLeanSymbol = symForDeg m
        , pnChildren   = []
        }

      -- Zoom 2: chain-complex dimensions, Morse/Cartan anatomy & fiber kill
      lemmaNode = ProofNode
        { pnId         = spName ++ "_deg" ++ show m ++ "_anatomy"
        , pnZoom       = ZoomLemmas
        , pnKind       = if isKill then TheoremCut else InherentObstacle
        , pnTitle      = "Anatomie homologique et reduction de Morse (degre " ++ show m ++ ")"
        , pnSummary    = "Dimensions effectives (C_" ++ show (m - 1) ++ ", C_" ++ show m ++ ", C_" ++ show (m + 1)
                         ++ ") = (" ++ show dimPrev ++ ", " ++ show dimCurr ++ ", " ++ show dimNext
                         ++ "), dim Z_" ++ show m ++ " = " ++ show dimZ ++ "."
        , pnDetail     = killDesc
        , pnAbCpu      = abEst
        , pnCutCpu     = matOps
        , pnPeakMem    = peakMem
        , pnTrust      = case mPLoc of
                           Nothing -> TrustAbInitio
                           Just _  -> TrustCitedLit
        , pnLeanFile   = case mPLoc of
                           Nothing -> Just "EffectiveHomology/Reduction.lean"
                           Just _  -> Just "EffectiveHomology/CutShortcut.lean"
        , pnLeanSymbol = case mPLoc of
                           Nothing -> Just "bpl_reduction"
                           Just _  -> Just "cut_introduction_sound"
        , pnChildren   = [leafNode]
        }

      -- Zoom 1: human-scale blackboard step (Hurewicz + conceptual conclusion)
      topNode = ProofNode
        { pnId         = spName ++ "_deg" ++ show m
        , pnZoom       = ZoomBlackboard
        , pnKind       = if isKill then TheoremCut else CertifiedLeaf
        , pnTitle      = "Etage m = " ++ show m ++ " : pi_" ++ show m ++ "(" ++ spName ++ ") = " ++ grpStr
        , pnSummary    = "Par Hurewicz sur l'espace (" ++ show (m - 1) ++ ")-connexe de la tour de Whitehead, "
                         ++ "pi_" ++ show m ++ "(" ++ spName ++ ") = H_" ++ show m ++ "(X<" ++ show m ++ ">) = " ++ grpStr ++ "."
        , pnDetail     = killDesc
        , pnAbCpu      = abEst
        , pnCutCpu     = matOps
        , pnPeakMem    = peakMem
        , pnTrust      = maybe TrustAbInitio (const TrustProvedLean) mLeanFile
        , pnLeanFile   = mLeanFile
        , pnLeanSymbol = symForDeg m
        , pnChildren   = [lemmaNode]
        }
  emitProofNode topNode

-- | Execute a Whitehead tower calculation and record its full multi-zoom `ProofTrace`.
traceWhiteheadSpace
  :: String                 -- ^ Trace id
  -> String                 -- ^ Human title
  -> String                 -- ^ Mathematical statement
  -> SimplicialSet          -- ^ Space X
  -> Int                    -- ^ minK
  -> Int                    -- ^ maxK
  -> Maybe Int              -- ^ p-local mode
  -> Maybe String           -- ^ Lean certificate path
  -> (Int -> Maybe String)  -- ^ Lean theorem per degree
  -> IO ProofTrace
traceWhiteheadSpace tid title stmt sp minK maxK mPLoc mLeanFile symForDeg = do
  t0 <- getMonotonicTime
  (res, certData) <- whiteheadTowerWithCert sp minK maxK mPLoc True
  t1 <- getMonotonicTime
  let elapsedMs = round ((t1 - t0) * 1000.0) :: Int
      stages    = zipWith (\(m, h) hc -> (m, h, hc)) res (wcStages certData)
      (_, nodes) = runProofInsightM $
        mapM_ (stageToProofNode (ssName sp) mPLoc mLeanFile symForDeg maxK) stages
      resStr    = intercalate ", " [ "pi_" ++ show m ++ "=" ++ showHomology h | (m, h) <- res ]
      totAb     = sum (map pnAbCpu nodes)
      totCut    = sum (map pnCutCpu nodes)
      peakM     = maximum (1 : map pnPeakMem nodes)
  pure ProofTrace
    { ptId        = tid
    , ptTitle     = title
    , ptDomain    = "Homotopy (Whitehead Tower)"
    , ptEngine    = "SSM-Haskell"
    , ptStatement = stmt
    , ptResult    = resStr
    , ptElapsedMs = elapsedMs
    , ptAbCpu     = totAb
    , ptCutCpu    = totCut
    , ptPeakMem   = peakM
    , ptLeanCert  = mLeanFile
    , ptNodes     = nodes
    }

-- | Run the full curated suite of live homotopy proofs and export JSON + Markdown.
runProofTraces :: FilePath -> Maybe FilePath -> IO ()
runProofTraces jsonOut mMdOut = do
  tS2 <- traceWhiteheadSpace
    "ssm_s2_2_5"
    "Tour de Whitehead entiere de S^2 (pi_2..pi_5)"
    "Calcul ab initio de pi_2(S^2) a pi_5(S^2) sur Z via W-bar + BPL + Morse."
    (sphere 2) 2 5 Nothing
    (Just "EffectiveHomology/Certificates/EndToEndS2.lean")
    (\m -> Just ("witness_pi" ++ show m ++ "_valid"))

  tS3 <- traceWhiteheadSpace
    "ssm_s3_3_6"
    "Tour de Whitehead entiere de S^3 (pi_3..pi_6)"
    "Calcul ab initio de pi_3(S^3) a pi_6(S^3) sur Z (incluant Z/12 sans k-invariant)."
    (sphere 3) 3 6 Nothing
    (Just "EffectiveHomology/Certificates/EndToEndS3.lean")
    (\m -> if m <= 5 then Just ("witness_pi" ++ show m ++ "_valid") else Nothing)

  tM34 <- traceWhiteheadSpace
    "ssm_m3_4_7"
    "Conjecture 2 (seuil critique p = 2k+1 = 3) : pi_7(M(Z/3, 4))_(3)"
    "Verification ab initio du saut de rang au seuil critique p=3 ou la transpotence rencontre alpha_1."
    (mooreSpace 3 4) 4 7 (Just 3)
    (Just "EffectiveHomology/Certificates/CertM3_4_7.lean")
    (\_ -> Just "cert_Moore_3_4_7_3loc_valid")

  tM54 <- traceWhiteheadSpace
    "ssm_m5_4_7"
    "Conjecture 2 (regime p > 2k+1 : p = 5) : pi_7(M(Z/5, 4))_(5)"
    "Verification ab initio de l'absence de facteur supplementaire quand p > 2k+1."
    (mooreSpace 5 4) 4 7 (Just 5)
    (Just "EffectiveHomology/Certificates/CertM5_4_7.lean")
    (\_ -> Just "cert_Moore_5_4_7_5loc_valid")

  tM94 <- traceWhiteheadSpace
    "ssm_m9_4_7"
    "Conjecture 2 (seuil critique e = 2, m = 9) : pi_7(M(Z/9, 4))_(3)"
    "Verification ab initio de pi_7(M(Z/9, 4))_(3) = Z/9 + Z/3 (facteur alpha_1 independant de e)."
    (mooreSpace 9 4) 4 7 (Just 3)
    (Just "EffectiveHomology/Certificates/CertM9_4_7.lean")
    (\_ -> Just "cert_Moore_9_4_7_3loc_valid")

  tX23 <- traceWhiteheadSpace
    "ssm_x23_2_5"
    "Famille complexe X_{2,3} = CP^2 cup_{3i_2} e^3 : pi_5(X_{2,3})_(3) = Z/27"
    "Verification ab initio de la loi pi_{2k+1}(X_{k,m})_(m) = Z/(gcd(k+1,m) m^k) pour k=2, m=3."
    (attachMooreToCP 2 3) 2 5 (Just 3)
    (Just "EffectiveHomology/Certificates/CertCP2m3_5.lean")
    (\_ -> Just "cert_S0CP2m3_5_valid")

  let traces = [tS2, tS3, tM34, tM54, tM94, tX23]
  writeFile jsonOut (proofTracesToJson traces)
  putStrLn ("[SSM ProofHandler] Wrote " ++ show (length traces) ++ " traces to " ++ jsonOut)
  case mMdOut of
    Nothing -> pure ()
    Just mdPath -> do
      let md = unlines (map (renderProofTraceMd ZoomLemmas) traces)
      writeFile mdPath md
      putStrLn ("[SSM ProofHandler] Wrote human-readable Markdown proofs to " ++ mdPath)
