module SSM.Certificate
  ( WhiteheadCertData (..)
  , TwistStepData (..)
  , SimplicialWitnessData (..)
  , EndToEndCertData (..)
  , renderLeanCertificate
  , renderEndToEndCertificate
  ) where

import Data.List (intercalate)
import SSM.Chain (AbSm (..), Gmsm (..))
import SSM.SNF

data WhiteheadCertData = WhiteheadCertData
  { wcSpaceName :: !String
  , wcPLocal    :: !(Maybe Int)
  , wcStages    :: ![HomologyCertData]
  } deriving (Eq, Show)

data TwistStepData = TwistStepData
  { tsDegree   :: !Int
  , tsModulus  :: !Int
  , tsCocTable :: ![(Gmsm, Int)]
  } deriving (Eq, Show)

data SimplicialWitnessData = SimplicialWitnessData
  { swStageIndex :: !Int                    -- ^ Index of space X_k in the tower
  , swCert       :: !HomologyCertData
  , swGPrev      :: ![[(Gmsm, Int)]]
  , swGCurr      :: ![[(Gmsm, Int)]]
  , swGNext      :: ![[(Gmsm, Int)]]
  , swFCurrTbl   :: ![(Gmsm, [Int])]
  } deriving (Eq, Show)

data EndToEndCertData = EndToEndCertData
  { eeSpaceName :: !String
  , eeBaseLean  :: !String                  -- ^ e.g. "sphere 2" or "sphere 3"
  , eeTwists    :: ![TwistStepData]         -- ^ X_0 -> X_1 -> X_2 -> ...
  , eeWitnesses :: ![SimplicialWitnessData]
  } deriving (Eq, Show)

fmtList :: Show a => [a] -> String
fmtList xs = "[" ++ intercalate ", " (map show xs) ++ "]"

fmtMat :: Matrix -> String
fmtMat []   = "[]"
fmtMat rows = "[" ++ intercalate ", " (map fmtList rows) ++ "]"

indent :: Int -> String -> String
indent n s = replicate n ' ' ++ s

renderSNF :: Int -> SNFCertData -> [String]
renderSNF ind c =
  map (indent ind)
    [ "{ rows := " ++ show (certRows c)
    , ", cols := " ++ show (certCols c)
    , ", mat  := " ++ fmtMat (certMat c)
    , ", u    := " ++ fmtMat (certU c)
    , ", uInv := " ++ fmtMat (certUInv c)
    , ", d    := " ++ fmtMat (certD c)
    , ", v    := " ++ fmtMat (certV c)
    , ", vInv := " ++ fmtMat (certVInv c)
    , ", diag := " ++ fmtList (certDiag c)
    , "}"
    ]

renderStage :: Int -> HomologyCertData -> [String]
renderStage ind s =
  [ indent ind ("{ degree        := " ++ show (hcDegree s))
  , indent ind (", dimPrev       := " ++ show (hcDimPrev s))
  , indent ind (", dimCurr       := " ++ show (hcDimCurr s))
  , indent ind (", dimNext       := " ++ show (hcDimNext s))
  , indent ind (", mOut          := " ++ fmtMat (hcMOut s))
  , indent ind (", mIn           := " ++ fmtMat (hcMIn s))
  , indent ind ", snfOut        :="
  ] ++ renderSNF (ind + 4) (hcSnfOut s) ++
  [ indent ind (", dimZ          := " ++ show (hcDimZ s))
  , indent ind (", kerProj       := " ++ fmtMat (hcKerProj s))
  , indent ind (", bMat          := " ++ fmtMat (hcBMat s))
  , indent ind ", snfIn         :="
  ] ++ renderSNF (ind + 4) (hcSnfIn s) ++
  [ indent ind (", expectedGroup := " ++ fmtList (hcExpectedGroup s))
  , indent ind "}"
  ]

fmtIntLean :: Int -> String
fmtIntLean x
  | x < 0     = "(" ++ show x ++ ")"
  | otherwise = show x

fmtGmsm :: Gmsm -> String
fmtGmsm (GBase n)      = "(Gmsm.base " ++ fmtIntLean n ++ ")"
fmtGmsm (GBar xs)      = "(Gmsm.bar [" ++ intercalate ", " (map fmtIntLean xs) ++ "])"
fmtGmsm (GWBar xs)     = "(Gmsm.wbar [" ++ intercalate ", " (map fmtAbSm xs) ++ "])"
fmtGmsm (GCrPr a b)    = "(Gmsm.crpr " ++ fmtAbSm a ++ " " ++ fmtAbSm b ++ ")"
fmtGmsm (GWedgeL _)    = "(Gmsm.base 0)" -- wedge witnesses use SNF cert
fmtGmsm (GWedgeR _)    = "(Gmsm.base 0)"
fmtGmsm (GSusp _)      = "(Gmsm.base 0)"

fmtAbSm :: AbSm -> String
fmtAbSm (AbSm d g) = "(AbSm.mk " ++ show d ++ " " ++ fmtGmsm g ++ ")"

fmtSComb :: [(Gmsm, Int)] -> String
fmtSComb xs = "[" ++ intercalate ", " [ "(" ++ fmtGmsm g ++ ", " ++ fmtIntLean c ++ ")" | (g, c) <- xs ] ++ "]"

fmtCocTbl :: [(Gmsm, Int)] -> String
fmtCocTbl = fmtSComb

fmtFCurrTbl :: [(Gmsm, [Int])] -> String
fmtFCurrTbl xs =
  "[" ++ intercalate ", "
    [ "(" ++ fmtGmsm g ++ ", [" ++ intercalate ", " (map fmtIntLean v) ++ "])"
    | (g, v) <- xs ]
  ++ "]"

-- | Render a standard SNF Whitehead certificate module (0 sorry, 0 axiom, pure decide).
renderLeanCertificate :: String -> WhiteheadCertData -> String
renderLeanCertificate declName wc =
  let pLocalLean = case wcPLocal wc of
        Nothing -> "none"
        Just p  -> "some " ++ show p
      stageBlocks = zipWith (\idx st ->
        let prefix = if idx == (0 :: Int) then "    [ " else "    , "
            ls = renderStage 6 st
        in case ls of
             (h:t) -> (prefix ++ drop 6 h) : t
             []    -> []
        ) [0..] (wcStages wc)
      stagesLines =
        if null (wcStages wc)
        then ["    []"]
        else concat stageBlocks ++ ["    ]"]
      summaryComment = intercalate ", "
        [ "pi_" ++ show (hcDegree s) ++ " = " ++ fmtGrp (hcExpectedGroup s)
        | s <- wcStages wc ]
      fmtGrp [] = "0"
      fmtGrp ds = intercalate " + " (map (\d -> if d == 0 then "Z" else "Z/" ++ show d) ds)
  in unlines $
    [ "/-"
    , "  Auto-generated SSM (Serre-Schoen Machine) Lean 4 Certificate"
    , "  Space  : " ++ wcSpaceName wc ++ maybe "" (\p -> " (" ++ show p ++ "-local)") (wcPLocal wc)
    , "  Groups : " ++ summaryComment
    , "  Verified by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide)."
    , "-/"
    , "import EffectiveHomology.CertSNF"
    , ""
    , "open EffectiveHomology.CertSNF"
    , ""
    , "namespace EffectiveHomology.Certificates"
    , ""
    , "def " ++ declName ++ " : WhiteheadCert :="
    , "  { spaceName := " ++ show (wcSpaceName wc)
    , "  , pLocal    := " ++ pLocalLean
    , "  , stages    :="
    ] ++ stagesLines ++
    [ "  }"
    , ""
    , "theorem " ++ declName ++ "_valid : " ++ declName ++ ".isValid = true := by"
    , "  decide"
    , ""
    , "end EffectiveHomology.Certificates"
    ]

-- | Render an END-TO-END simplicial + SNF Lean 4 certificate:
--   reconstructs X_0 = sphere n, X_1 = X_0 x_tau K(G_1, ...), ... INSIDE Lean 4
--   and proves by pure kernel `decide` that g : C_hat_*(X_k) -> C_*(X_k) is a split
--   chain morphism on the ACTUAL simplicial faces of X_k AND H_m(C_hat) ≅ G_m !
renderEndToEndCertificate :: String -> EndToEndCertData -> String
renderEndToEndCertificate nsName ee =
  let fmtGrp [] = "0"
      fmtGrp ds = intercalate " + " (map (\d -> if d == 0 then "Z" else "Z/" ++ show d) ds)
      summaryComment = intercalate ", "
        [ "pi_" ++ show (hcDegree (swCert w)) ++ " = " ++ fmtGrp (hcExpectedGroup (swCert w))
        | w <- eeWitnesses ee ]
      twistDefs = concat $ zipWith (\idx ts ->
        let prev = "X" ++ show idx
            curr = "X" ++ show (idx + 1 :: Int)
            tbl  = "cocTbl" ++ show (idx + 1 :: Int)
            fib  = "(kGN " ++ show (tsModulus ts) ++ " " ++ show (tsDegree ts - 1) ++ ")"
            lbl  = show ("X_" ++ show (idx + 1 :: Int))
        in [ "def " ++ tbl ++ " : List (Gmsm × Int) :="
           , "  " ++ fmtCocTbl (tsCocTable ts)
           , ""
           , "def " ++ curr ++ " : SSet :="
           , "  twistedProduct " ++ prev ++ " " ++ fib
           , "    (cocycleToTwist " ++ prev ++ " " ++ show (tsDegree ts) ++ " "
             ++ show (tsModulus ts) ++ " (lookupCocycle " ++ tbl ++ ")) " ++ lbl
           , ""
           ]
        ) [0 :: Int ..] (eeTwists ee)

      witnessDefs = concatMap (\w ->
        let deg  = hcDegree (swCert w)
            xVar = "X" ++ show (swStageIndex w)
            wVar = "witness_pi" ++ show deg
        in [ "def " ++ wVar ++ " : SimplicialStageWitness :="
           , "  { stageCert :="
           ] ++ renderStage 6 (swCert w) ++
           [ "  , gPrev     := [" ++ intercalate ", " (map fmtSComb (swGPrev w)) ++ "]"
           , "  , gCurr     := [" ++ intercalate ", " (map fmtSComb (swGCurr w)) ++ "]"
           , "  , gNext     := [" ++ intercalate ", " (map fmtSComb (swGNext w)) ++ "]"
           , "  , fCurrTbl  := " ++ fmtFCurrTbl (swFCurrTbl w)
           , "  }"
           , ""
           , "theorem " ++ wVar ++ "_valid : SimplicialStageWitness.isValid " ++ xVar ++ " " ++ wVar ++ " = true := by"
           , "  decide"
           , ""
           ]
        ) (eeWitnesses ee)
  in unlines $
    [ "/-"
    , "  Auto-generated END-TO-END Simplicial + SNF Lean 4 Certificate (Voie A)"
    , "  Space  : " ++ eeSpaceName ee
    , "  Groups : " ++ summaryComment
    , "  Every tower space X_0, X_1, ... is reconstructed directly in Lean 4 from `" ++ eeBaseLean ee ++ "`,"
    , "  and every split chain morphism g : C_hat_*(X_k) -> C_*(X_k) + SNF homology is verified"
    , "  by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide)."
    , "-/"
    , if take 7 (eeBaseLean ee) == "sphere "
      then "import EffectiveHomology.SimplicialCert"
      else "import EffectiveHomology.ExtraSpaces"
    , ""
    , "open EffectiveHomology.CertSNF"
    , "open EffectiveHomology.SimplicialCert"
    , ""
    , "set_option maxRecDepth 200000"
    , "set_option maxHeartbeats 8000000"
    , ""
    , "namespace EffectiveHomology.EndToEnd." ++ nsName
    , ""
    , "def X0 : SSet := " ++ eeBaseLean ee
    , ""
    ] ++ twistDefs ++ witnessDefs ++
    [ "end EffectiveHomology.EndToEnd." ++ nsName
    ]
