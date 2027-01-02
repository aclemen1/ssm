{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}

{-|
Module      : ComputableCores
Description : Reusable, domain-agnostic Haskell core library for
              *Computable Cores: A Dialectica Theory of Effective Mathematics*
              (Alain Clement, Universite de Lausanne).

ZERO topology, ZERO abelian, ZERO baked-in cost assumptions.
Any mathematical domain (constructive abelian categories / CAP, geometric group theory,
omega-automata, proof mining / metric spaces, commutative algebra / Grobner bases,
persistent homology / TDA) plugs in cleanly as a client importing `ComputableCores`.
-}
module ComputableCores
  ( -- * Layer I: Core foundation — (C, |>, bot), Dialectica (-)^perp, relative monad & free/cofree Ind_C / Pro_C
    Calc (..)
  , calcBot
  , calcShift
  , extComp
  , syncMax
  , DialLens (..)
  , dialId
  , dialComp
  , SimpleLens
  , perpSimple
  , DialRelM (..)
  , drPure
  , drBind
  , drTrack
  , SetDirectSystem (..)
  , sdsMapTo
  , checkSetCalc
  , SetInverseSystem (..)
  , sisProjTo
  , checkSetMLCalc
  , konigThresholds
  , konigBranch
    -- * Layer II: Plotkin-Power Algebraic Effects & Plug-and-Play Handlers (incl. h_prose)
  , FreeEff (..)
  , effBind
  , evalFreeEff
  , UniversalCost (..)
  , uCostZero
  , uCostAdd
  , UniversalBracket (..)
  , uBracketZero
  , uBracketAdd
  , CostM (..)
  , BracketM (..)
  , PureM (..)
  , ProofStep (..)
  , ProofDoc
  , ProseM (..)
  , proseStep
  , renderLatexProof
  , renderMarkdownProof
  , HandlerTriple (..)
  , runWithAllHandlers
  , HandlerQuad (..)
  , runWithQuadHandlers
    -- * Layer IIb: Asymptotic CPU & Peak-Memory Handlers (Omega / O)
  , GrowthClass (..)
  , evalGrowth
  , gMax
  , gMul
  , gComp
  , prettyGrowth
  , ResourceCost (..)
  , rcZero
  , rcSeq
  , rcPar
  , rcRepeat
  , AsympProfile (..)
  , apOne
  , apSeq
  , apPar
  , apRepeat
  , prettyAsympProfile
  , ResourceM (..)
  , AsympM (..)
  , HandlerPenta (..)
  , runWithPentaHandlers
    -- * Layer IIc: Cut-Introduction & Certified Shortcuts (Provenance + Differential Audit)
  , TrustLevel (..)
  , CutTag (..)
  , CutTrace (..)
  , ctOne
  , ctSeq
  , CutM (..)
  , CutLibrary
  , emptyCuts
  , withCuts
  , differentialShortcutAudit
    -- * Layer IId: Human-Scale Intelligibility & Complexity Anatomy Handler (h_insight)
  , ZoomLevel (..)
  , zoomRank
  , ComplexityKind (..)
  , InsightEvent (..)
  , ComplexityAnatomy (..)
  , caZero
  , caSeq
  , filterZoom
  , InsightM (..)
  , withInsight
    -- * Layer IIe: Human-Readable Drill-Down Proof Trees & JSON Export (h_proof_insight)
  , ProofNode (..)
  , ProofTrace (..)
  , ProofInsightM (..)
  , emitProofNode
  , filterProofNodes
  , renderProofTraceMd
  , proofTraceToJson
  , proofTracesToJson
    -- * Cross-domain primitives: Quantitative McKinsey & TDA Persistence Barcodes
  , McKinseyDecision (..)
  , mckinseyDecide
  , BarcodeInterval (..)
  , barcodeDialecticaWitness
  ) where

import Data.List (intercalate, nub)

-- ---------------------------------------------------------------------------
-- 1. Layer I: Core foundation — (C, |>, bot) & Dialectica lenses
-- ---------------------------------------------------------------------------

data Calc = Calc
  { calcAlpha :: Int -> Int
  , calcBeta  :: Int -> Int
  , calcLabel :: !String
  }

instance Show Calc where
  show = calcLabel

calcBot :: Calc
calcBot = Calc id id "bot"

calcShift :: Int -> Int -> String -> Calc
calcShift a b lbl = Calc (\i -> max i a) (\j -> j + b) lbl

-- | Non-commutative sequential composition: beta = beta_1 o beta_2.
extComp :: Calc -> Calc -> Calc
extComp s1 s2 = Calc
  { calcAlpha = \i -> max (calcAlpha s1 i) (calcAlpha s2 i)
  , calcBeta  = calcBeta s1 . calcBeta s2
  , calcLabel = "(" ++ calcLabel s1 ++ " |> " ++ calcLabel s2 ++ ")"
  }

-- | Parallel synchronization (lower bound): pointwise max.
syncMax :: Calc -> Calc -> Calc
syncMax s1 s2 = Calc
  { calcAlpha = \i -> max (calcAlpha s1 i) (calcAlpha s2 i)
  , calcBeta  = \j -> max (calcBeta s1 j) (calcBeta s2 j)
  , calcLabel = "(" ++ calcLabel s1 ++ " v " ++ calcLabel s2 ++ ")"
  }

data DialLens uA xA uB xB = DialLens
  { dlFwd :: uA -> uB
  , dlBwd :: uA -> xB -> xA
  }

dialId :: DialLens u x u x
dialId = DialLens id (\_ x -> x)

dialComp :: DialLens uB xB uC xC -> DialLens uA xA uB xB -> DialLens uA xA uC xC
dialComp g f = DialLens
  { dlFwd = dlFwd g . dlFwd f
  , dlBwd = \uA xC -> dlBwd f uA (dlBwd g (dlFwd f uA) xC)
  }

type SimpleLens a b = (a -> b, b -> a)

-- | Dialectica linear negation (-)^perp swaps forward and backward channels,
--   reversing composition: perpSimple (g . f) == perpSimple f . perpSimple g.
perpSimple :: SimpleLens a b -> SimpleLens b a
perpSimple (f, b) = (b, f)

-- ---------------------------------------------------------------------------
-- 1b. Layer I (cont.): Canonical Dialectica Relative Monad & Free/Cofree Envelopes
-- ---------------------------------------------------------------------------

data DialRelM a = DialRelM
  { drVal   :: a
  , drBound :: Calc
  }

drPure :: a -> DialRelM a
drPure a = DialRelM a calcBot

drBind :: DialRelM a -> (a -> DialRelM b) -> DialRelM b
drBind (DialRelM a s1) k =
  let DialRelM b s2 = k a
  in DialRelM b (extComp s2 s1)

drTrack :: Calc -> a -> DialRelM a
drTrack s a = DialRelM a s

data SetDirectSystem a = SetDirectSystem
  { sdsName :: !String
  , sdsObj  :: Int -> [a]
  , sdsMap  :: Int -> a -> a
  }

sdsMapTo :: SetDirectSystem a -> Int -> Int -> a -> a
sdsMapTo sys j k x
  | k <= j    = x
  | otherwise = sdsMapTo sys (j + 1) k (sdsMap sys j x)

-- | Universal non-abelian Ind_C verifier (pair equalization, NO zero required).
checkSetCalc :: Eq a => SetDirectSystem a -> Calc -> Int -> (Bool, [(Int, a, a, Int)])
checkSetCalc sys sig maxStage =
  let kViolations =
        [ (j, x, y, m)
        | j <- [0 .. maxStage]
        , let k = calcBeta sig j
        , k <= maxStage
        , x <- sdsObj sys j
        , y <- sdsObj sys j
        , m <- [k + 1 .. maxStage]
        , sdsMapTo sys j m x == sdsMapTo sys j m y
        , sdsMapTo sys j k x /= sdsMapTo sys j k y
        ]
      eOk = and
        [ or [ sdsMapTo sys j k y == sdsMapTo sys m k x
             | y <- sdsObj sys j
             , k <- [max j m .. maxStage]
             ]
        | i <- [0 .. maxStage]
        , let j = calcAlpha sig i
        , j <= maxStage
        , m <- [0 .. maxStage]
        , x <- sdsObj sys m
        ]
  in (eOk && null kViolations, kViolations)

data SetInverseSystem a = SetInverseSystem
  { sisName :: !String
  , sisObj  :: Int -> [a]
  , sisProj :: Int -> a -> a
  }

sisProjTo :: SetInverseSystem a -> Int -> Int -> a -> a
sisProjTo sys j k x
  | k <= j    = x
  | otherwise = sisProjTo sys j (k - 1) (sisProj sys (k - 1) x)

-- | Universal non-abelian Pro_C Mittag-Leffler verifier.
checkSetMLCalc :: Eq a => SetInverseSystem a -> Calc -> Int -> Bool
checkSetMLCalc sys sig maxStage = and
  [ let imK = nub [ sisProjTo sys j k x | x <- sisObj sys k ]
        imM = nub [ sisProjTo sys j m x | x <- sisObj sys m ]
    in length imK == length imM && all (`elem` imM) imK
  | j <- [0 .. maxStage]
  , let k = calcBeta sig j
  , k <= maxStage
  , m <- [k .. maxStage]
  ]

konigThresholds :: (Int -> Int) -> Int -> Int
konigThresholds beta = go
  where
    go 0 = beta 0
    go n = max (go (n - 1) + 1) (beta n)

-- | Constructive Quantitative Konig's Lemma extractor.
konigBranch :: Eq a => SetInverseSystem a -> (Int -> Int) -> a -> Int -> [a]
konigBranch sys beta v0 depth =
  let ks = [ konigThresholds beta n | n <- [0 .. depth] ]
      vs = buildV 0 v0
      buildV n vn
        | n >= depth = [vn]
        | otherwise  =
            let kn   = ks !! n
                kn1  = ks !! (n + 1)
                tgt  = sisProjTo sys n kn vn
                lifts = [ u | u <- sisObj sys kn1, sisProjTo sys n kn1 u == tgt ]
            in case lifts of
                 (vn1 : _) -> vn : buildV (n + 1) vn1
                 [] -> error ("konigBranch: Mittag-Leffler violated at level " ++ show n)
  in [ sisProjTo sys n (ks !! n) vn | (n, vn) <- zip [0 .. depth] vs ]

-- ---------------------------------------------------------------------------
-- 2. Layer II: Plotkin-Power Algebraic Effects & Plug-and-Play Handlers
-- ---------------------------------------------------------------------------

data FreeEff op a where
  EffPure :: a -> FreeEff op a
  EffCall :: op r -> (r -> FreeEff op a) -> FreeEff op a

effBind :: FreeEff op a -> (a -> FreeEff op b) -> FreeEff op b
effBind (EffPure a)   f = f a
effBind (EffCall o k) f = EffCall o (\r -> effBind (k r) f)

instance Functor (FreeEff op) where
  fmap g m = effBind m (EffPure . g)

instance Applicative (FreeEff op) where
  pure = EffPure
  mf <*> ma = effBind mf (\f -> fmap f ma)

instance Monad (FreeEff op) where
  (>>=) = effBind

evalFreeEff :: Monad m => (forall r. op r -> m r) -> FreeEff op a -> m a
evalFreeEff _ (EffPure a)   = pure a
evalFreeEff h (EffCall o k) = h o >>= evalFreeEff h . k

data UniversalCost = UniversalCost
  { ucSteps     :: !Int
  , ucCoreCalls :: !Int
  , ucMaxWork   :: !Int
  } deriving (Eq, Show)

uCostZero :: UniversalCost
uCostZero = UniversalCost 0 0 0

uCostAdd :: UniversalCost -> UniversalCost -> UniversalCost
uCostAdd a b = UniversalCost
  { ucSteps     = ucSteps a + ucSteps b
  , ucCoreCalls = ucCoreCalls a + ucCoreCalls b
  , ucMaxWork   = max (ucMaxWork a) (ucMaxWork b)
  }

data UniversalBracket = UniversalBracket
  { ubLoSteps :: !Int
  , ubHiSteps :: !Int
  , ubLoWork  :: !Int
  , ubHiWork  :: !Int
  } deriving (Eq, Show)

uBracketZero :: UniversalBracket
uBracketZero = UniversalBracket 0 0 0 0

uBracketAdd :: UniversalBracket -> UniversalBracket -> UniversalBracket
uBracketAdd a b = UniversalBracket
  { ubLoSteps = ubLoSteps a + ubLoSteps b
  , ubHiSteps = ubHiSteps a + ubHiSteps b
  , ubLoWork  = max (ubLoWork a) (ubLoWork b)
  , ubHiWork  = max (ubHiWork a) (ubHiWork b)
  }

newtype CostM a = CostM { runCostM :: (a, UniversalCost) }
instance Functor CostM where fmap f (CostM (a, c)) = CostM (f a, c)
instance Applicative CostM where
  pure a = CostM (a, uCostZero)
  CostM (f, c1) <*> CostM (a, c2) = CostM (f a, uCostAdd c1 c2)
instance Monad CostM where
  CostM (a, c1) >>= k = let CostM (b, c2) = k a in CostM (b, uCostAdd c1 c2)

newtype BracketM a = BracketM { runBracketM :: (a, UniversalBracket) }
instance Functor BracketM where fmap f (BracketM (a, b)) = BracketM (f a, b)
instance Applicative BracketM where
  pure a = BracketM (a, uBracketZero)
  BracketM (f, b1) <*> BracketM (a, b2) = BracketM (f a, uBracketAdd b1 b2)
instance Monad BracketM where
  BracketM (a, b1) >>= k = let BracketM (b, b2) = k a in BracketM (b, uBracketAdd b1 b2)

newtype PureM a = PureM { runPureM :: a }
instance Functor PureM where fmap f (PureM a) = PureM (f a)
instance Applicative PureM where pure = PureM; PureM f <*> PureM a = PureM (f a)
instance Monad PureM where PureM a >>= k = k a

data HandlerTriple op = HandlerTriple
  { hPure    :: forall r. op r -> PureM r
  , hCost    :: forall r. op r -> CostM r
  , hBracket :: forall r. op r -> BracketM r
  }

runWithAllHandlers :: Eq a => HandlerTriple op -> FreeEff op a -> (a, UniversalCost, UniversalBracket, Bool)
runWithAllHandlers ht prog =
  let aPure            = runPureM (evalFreeEff (hPure ht) prog)
      (aCost, cost)    = runCostM (evalFreeEff (hCost ht) prog)
      (aBrk,  bracket) = runBracketM (evalFreeEff (hBracket ht) prog)
      sameRes          = (aPure == aCost) && (aPure == aBrk)
      inBracket        = ubLoSteps bracket <= ucSteps cost && ucSteps cost <= ubHiSteps bracket
  in (aPure, cost, bracket, sameRes && inBracket)

-- ---------------------------------------------------------------------------
-- 3b. On-the-Fly Proof Authoring Handler (h_prose / Certified Literate Math)
-- ---------------------------------------------------------------------------

-- | One structured step of a mathematical proof emitted on the fly by `h_prose`.
data ProofStep = ProofStep
  { psTitle         :: !String
  , psClaim         :: !String
  , psJustification :: !String
  , psWitnessTag    :: !String
  } deriving (Eq, Show)

type ProofDoc = [ProofStep]

newtype ProseM a = ProseM { runProseM :: (a, ProofDoc) }

instance Functor ProseM where
  fmap f (ProseM (a, doc)) = ProseM (f a, doc)

instance Applicative ProseM where
  pure a = ProseM (a, [])
  ProseM (f, d1) <*> ProseM (a, d2) = ProseM (f a, d1 ++ d2)

instance Monad ProseM where
  ProseM (a, d1) >>= k =
    let ProseM (b, d2) = k a
    in ProseM (b, d1 ++ d2)

-- | Emit a single narrated proof step alongside its computed return value.
proseStep :: String -> String -> String -> String -> a -> ProseM a
proseStep title claim just tag val =
  ProseM (val, [ProofStep title claim just tag])

-- | Quadruple of plug-and-play handlers on the SAME `FreeEff op a` program:
--   `h_pure`, `h_cost`, `h_bracket`, and `h_prose` (on-the-fly LaTeX proof writer).
data HandlerQuad op = HandlerQuad
  { hqPure    :: forall r. op r -> PureM r
  , hqCost    :: forall r. op r -> CostM r
  , hqBracket :: forall r. op r -> BracketM r
  , hqProse   :: forall r. op r -> ProseM r
  }

-- | Run all four handlers on the SAME syntax tree and certify:
--   (1) exact value agreement across pure, cost, bracket, and prose handlers;
--   (2) actual step cost inside the analytical `[lo, hi]` complexity bracket.
runWithQuadHandlers
  :: Eq a
  => HandlerQuad op
  -> FreeEff op a
  -> (a, UniversalCost, UniversalBracket, ProofDoc, Bool)
runWithQuadHandlers hq prog =
  let aPure            = runPureM (evalFreeEff (hqPure hq) prog)
      (aCost, cost)    = runCostM (evalFreeEff (hqCost hq) prog)
      (aBrk,  bracket) = runBracketM (evalFreeEff (hqBracket hq) prog)
      (aProse, doc)    = runProseM (evalFreeEff (hqProse hq) prog)
      sameRes          = (aPure == aCost) && (aPure == aBrk) && (aPure == aProse)
      inBracket        = ubLoSteps bracket <= ucSteps cost && ucSteps cost <= ubHiSteps bracket
  in (aPure, cost, bracket, doc, sameRes && inBracket)

-- | Render a `ProofDoc` emitted by `h_prose` into a publication-ready LaTeX
--   proposition + proof block (can be `\input` directly into a paper!).
renderLatexProof :: String -> String -> ProofDoc -> String -> String
renderLatexProof propTitle statement steps conclusion = unlines $
  [ "% Auto-generated on the fly by ComputableCores.h_prose (zero manual editing)"
  , "\\begin{proposition}[" ++ propTitle ++ "]"
  , statement
  , "\\end{proposition}"
  , "\\begin{proof}"
  , "\\begin{enumerate}"
  ]
  ++ concatMap renderStep steps
  ++ [ "\\end{enumerate}"
     , conclusion
     , "\\end{proof}"
     ]
  where
    renderStep st =
      [ "  \\item \\textbf{" ++ psTitle st ++ "} (\\texttt{" ++ escapeTag (psWitnessTag st) ++ "}): "
        ++ psClaim st ++ " \\emph{" ++ psJustification st ++ "}"
      ]
    escapeTag = concatMap (\c -> if c == '_' then "\\_" else [c])

-- | Render a `ProofDoc` into clean Markdown.
renderMarkdownProof :: String -> String -> ProofDoc -> String -> String
renderMarkdownProof propTitle statement steps conclusion = unlines $
  [ "**Proposition (" ++ propTitle ++ ").** " ++ statement
  , ""
  , "*Proof (generated on the fly by `h_prose`):*"
  ]
  ++ zipWith (\i st -> show (i :: Int) ++ ". **" ++ psTitle st ++ "** (`"
                       ++ psWitnessTag st ++ "`): " ++ psClaim st
                       ++ " *" ++ psJustification st ++ "*") [1..] steps
  ++ [ "", conclusion ]

-- ---------------------------------------------------------------------------
-- 3c. Asymptotic CPU Time & Peak-Memory Handlers (Omega / O)
-- ---------------------------------------------------------------------------

data GrowthClass
  = GConst
  | GPolyLog !Int !Int   -- ^ (n+1)^d * (log2(n+2))^k
  | GExp !Int            -- ^ (b+2)^n (b >= 0 => base >= 2)
  | GDoubleExp           -- ^ 2^(2^n)
  deriving (Eq, Show)

log2Int :: Int -> Int
log2Int m
  | m < 2     = 0
  | otherwise = 1 + log2Int (m `div` 2)

evalGrowth :: GrowthClass -> Int -> Integer
evalGrowth GConst _ = 1
evalGrowth (GPolyLog d k) n =
  (toInteger (max 0 n) + 1) ^ max 0 d * (toInteger (max 1 (log2Int (max 0 n + 2)))) ^ max 0 k
evalGrowth (GExp b) n = (toInteger (max 0 b + 2)) ^ max 0 n
evalGrowth GDoubleExp n = (2 :: Integer) ^ ((2 :: Integer) ^ max 0 n)

growthRank :: GrowthClass -> (Int, Int, Int)
growthRank GConst         = (0, 0, 0)
growthRank (GPolyLog d k) = (1, d, k)
growthRank (GExp b)       = (2, b, 0)
growthRank GDoubleExp     = (3, 0, 0)

gMax :: GrowthClass -> GrowthClass -> GrowthClass
gMax a b = if growthRank a <= growthRank b then b else a

gMul :: GrowthClass -> GrowthClass -> GrowthClass
gMul GConst g = g
gMul g GConst = g
gMul (GPolyLog d1 k1) (GPolyLog d2 k2) = GPolyLog (d1 + d2) (k1 + k2)
gMul (GExp b1) (GExp b2) = GExp ((b1 + 2) * (b2 + 2) - 2)
gMul (GExp b) (GPolyLog _ _) = GExp (b + 1)
gMul (GPolyLog _ _) (GExp b) = GExp (b + 1)
gMul GDoubleExp _ = GDoubleExp
gMul _ GDoubleExp = GDoubleExp

gComp :: GrowthClass -> GrowthClass -> GrowthClass
gComp GConst _ = GConst
gComp _ GConst = GConst
gComp (GPolyLog d1 _) (GPolyLog d2 _) = GPolyLog (d1 * d2 + 1) 0
gComp (GExp b) (GPolyLog 0 _) = GPolyLog (b + 2) 0
gComp (GExp b) (GPolyLog 1 0) = GExp b
gComp (GExp _) (GPolyLog _ _) = GDoubleExp
gComp (GPolyLog d _) (GExp b) = GExp ((b + 2) ^ max 1 d - 2)
gComp (GExp _) (GExp _) = GDoubleExp
gComp GDoubleExp _ = GDoubleExp
gComp _ GDoubleExp = GDoubleExp

prettyGrowth :: GrowthClass -> String
prettyGrowth GConst = "1"
prettyGrowth (GPolyLog 0 0) = "1"
prettyGrowth (GPolyLog 0 1) = "log n"
prettyGrowth (GPolyLog 0 k) = "log^" ++ show k ++ " n"
prettyGrowth (GPolyLog 1 0) = "n"
prettyGrowth (GPolyLog d 0) = "n^" ++ show d
prettyGrowth (GPolyLog 1 1) = "n log n"
prettyGrowth (GPolyLog d 1) = "n^" ++ show d ++ " log n"
prettyGrowth (GPolyLog d k) = "n^" ++ show d ++ " log^" ++ show k ++ " n"
prettyGrowth (GExp b)       = show (b + 2) ++ "^n"
prettyGrowth GDoubleExp     = "2^(2^n)"

-- | Concrete CPU + Peak-Memory resource usage:
--   sequential composition ADDS cpuOps and takes MAX of peakMem.
data ResourceCost = ResourceCost
  { rcCpuOps  :: !Int
  , rcPeakMem :: !Int
  } deriving (Eq, Show)

rcZero :: ResourceCost
rcZero = ResourceCost 0 0

rcSeq :: ResourceCost -> ResourceCost -> ResourceCost
rcSeq a b = ResourceCost (rcCpuOps a + rcCpuOps b) (max (rcPeakMem a) (rcPeakMem b))

rcPar :: ResourceCost -> ResourceCost -> ResourceCost
rcPar a b = ResourceCost (rcCpuOps a + rcCpuOps b) (rcPeakMem a + rcPeakMem b)

rcRepeat :: Int -> ResourceCost -> ResourceCost
rcRepeat r c
  | r <= 0    = rcZero
  | otherwise = ResourceCost (r * rcCpuOps c) (rcPeakMem c)

-- | Bilateral asymptotic CPU & peak-memory specification [Omega(lo), O(hi)].
data AsympProfile = AsympProfile
  { apCpuLo :: !GrowthClass
  , apCpuHi :: !GrowthClass
  , apMemLo :: !GrowthClass
  , apMemHi :: !GrowthClass
  } deriving (Eq, Show)

apOne :: AsympProfile
apOne = AsympProfile GConst GConst GConst GConst

apSeq :: AsympProfile -> AsympProfile -> AsympProfile
apSeq a b = AsympProfile
  { apCpuLo = gMax (apCpuLo a) (apCpuLo b)
  , apCpuHi = gMax (apCpuHi a) (apCpuHi b)
  , apMemLo = gMax (apMemLo a) (apMemLo b)
  , apMemHi = gMax (apMemHi a) (apMemHi b)
  }

apPar :: AsympProfile -> AsympProfile -> AsympProfile
apPar = apSeq

apRepeat :: GrowthClass -> AsympProfile -> AsympProfile
apRepeat r p = p
  { apCpuLo = gMul r (apCpuLo p)
  , apCpuHi = gMul r (apCpuHi p)
  }

prettyAsympProfile :: AsympProfile -> String
prettyAsympProfile p =
  "CPU: [Omega(" ++ prettyGrowth (apCpuLo p) ++ "), O(" ++ prettyGrowth (apCpuHi p) ++ ")] | " ++
  "Mem: [Omega(" ++ prettyGrowth (apMemLo p) ++ "), O(" ++ prettyGrowth (apMemHi p) ++ ")]"

newtype ResourceM a = ResourceM { runResourceM :: (a, ResourceCost) }
instance Functor ResourceM where fmap f (ResourceM (a, c)) = ResourceM (f a, c)
instance Applicative ResourceM where
  pure a = ResourceM (a, rcZero)
  ResourceM (f, c1) <*> ResourceM (a, c2) = ResourceM (f a, rcSeq c1 c2)
instance Monad ResourceM where
  ResourceM (a, c1) >>= k = let ResourceM (b, c2) = k a in ResourceM (b, rcSeq c1 c2)

newtype AsympM a = AsympM { runAsympM :: (a, Maybe AsympProfile) }
instance Functor AsympM where fmap f (AsympM (a, p)) = AsympM (f a, p)
instance Applicative AsympM where
  pure a = AsympM (a, Nothing)
  AsympM (f, p1) <*> AsympM (a, p2) = AsympM (f a, combAsymp p1 p2)
instance Monad AsympM where
  AsympM (a, p1) >>= k = let AsympM (b, p2) = k a in AsympM (b, combAsymp p1 p2)

combAsymp :: Maybe AsympProfile -> Maybe AsympProfile -> Maybe AsympProfile
combAsymp Nothing x = x
combAsymp x Nothing = x
combAsymp (Just a) (Just b) = Just (apSeq a b)

-- | Five-handler bundle adding `h_asymp` (CPU & peak-memory Omega/O) alongside
--   pure, cost, bracket, and prose handlers on the exact same `FreeEff op a` AST.
data HandlerPenta op = HandlerPenta
  { hpPure    :: forall r. op r -> PureM r
  , hpCost    :: forall r. op r -> CostM r
  , hpBracket :: forall r. op r -> BracketM r
  , hpProse   :: forall r. op r -> ProseM r
  , hpAsymp   :: forall r. op r -> AsympM r
  }

runWithPentaHandlers
  :: Eq a
  => HandlerPenta op
  -> FreeEff op a
  -> (a, UniversalCost, UniversalBracket, ProofDoc, AsympProfile, Bool)
runWithPentaHandlers hp prog =
  let aPure            = runPureM (evalFreeEff (hpPure hp) prog)
      (aCost, cost)    = runCostM (evalFreeEff (hpCost hp) prog)
      (aBrk,  bracket) = runBracketM (evalFreeEff (hpBracket hp) prog)
      (aProse, doc)    = runProseM (evalFreeEff (hpProse hp) prog)
      (aAsy,  mProf)   = runAsympM (evalFreeEff (hpAsymp hp) prog)
      prof             = maybe apOne id mProf
      sameRes          = (aPure == aCost) && (aPure == aBrk)
                      && (aPure == aProse) && (aPure == aAsy)
      inBracket        = ubLoSteps bracket <= ucSteps cost && ucSteps cost <= ubHiSteps bracket
  in (aPure, cost, bracket, doc, prof, sameRes && inBracket)

-- ---------------------------------------------------------------------------
-- 3d. Cut-Introduction & Certified Shortcuts (Provenance + Differential Audit)
-- ---------------------------------------------------------------------------

data TrustLevel
  = TrustAbInitio    -- ^ Level 0: pure Core computation, zero external cuts
  | TrustProvedLean  -- ^ Level 1: shortcut equivalence proved in Lean 4 kernel
  | TrustCitedLit    -- ^ Level 2: established literature theorem (e.g. Cartan 1954/55)
  deriving (Eq, Show)

data CutTag = CutTag
  { ctName  :: !String
  , ctLevel :: !TrustLevel
  } deriving (Eq, Show)

data CutTrace = CutTrace
  { ctrCost :: !ResourceCost
  , ctrCuts :: ![CutTag]
  } deriving (Eq, Show)

ctOne :: CutTrace
ctOne = CutTrace rcZero []

ctSeq :: CutTrace -> CutTrace -> CutTrace
ctSeq a b = CutTrace (rcSeq (ctrCost a) (ctrCost b)) (ctrCuts a ++ ctrCuts b)

newtype CutM a = CutM { runCutM :: (a, CutTrace) }
instance Functor CutM where fmap f (CutM (a, t)) = CutM (f a, t)
instance Applicative CutM where
  pure a = CutM (a, ctOne)
  CutM (f, t1) <*> CutM (a, t2) = CutM (f a, ctSeq t1 t2)
instance Monad CutM where
  CutM (a, t1) >>= k = let CutM (b, t2) = k a in CutM (b, ctSeq t1 t2)

-- | A cut library maps primitive operations to optional compressed substitutes.
type CutLibrary op = forall r. op r -> Maybe (r, ResourceCost, CutTag)

emptyCuts :: CutLibrary op
emptyCuts _ = Nothing

-- | Cut-introduction middleware: intercepts calls matching `lib` and logs cut provenance.
withCuts :: (forall r. op r -> ResourceM r) -> CutLibrary op -> (forall r. op r -> CutM r)
withCuts hAb lib op =
  case lib op of
    Nothing ->
      let (v, c) = runResourceM (hAb op)
      in CutM (v, CutTrace c [])
    Just (vCut, cCut, tag) ->
      CutM (vCut, CutTrace cCut [tag])

-- | Differential audit on overlap domain: checks value equality and resource compression.
differentialShortcutAudit
  :: Eq a
  => (forall r. op r -> ResourceM r)
  -> CutLibrary op
  -> FreeEff op a
  -> (a, a, ResourceCost, CutTrace, Bool)
differentialShortcutAudit hAb lib prog =
  let (vAb, cAb)    = runResourceM (evalFreeEff hAb prog)
      (vCut, trace) = runCutM (evalFreeEff (withCuts hAb lib) prog)
      cCut          = ctrCost trace
      ok            = (vAb == vCut)
                   && (rcCpuOps cCut <= rcCpuOps cAb)
                   && (rcPeakMem cCut <= rcPeakMem cAb)
  in (vAb, vCut, cAb, trace, ok)

-- ---------------------------------------------------------------------------
-- 3d. Layer IId: Human-Scale Intelligibility & Complexity Anatomy (h_insight)
-- ---------------------------------------------------------------------------

data ZoomLevel = ZoomBlackboard | ZoomLemmas | ZoomFullCert
  deriving (Eq, Ord, Show)

zoomRank :: ZoomLevel -> Int
zoomRank ZoomBlackboard = 1
zoomRank ZoomLemmas     = 2
zoomRank ZoomFullCert   = 3

data ComplexityKind = InherentObstacle | TheoremCut | CertifiedLeaf
  deriving (Eq, Show)

data InsightEvent = InsightEvent
  { ieZoom   :: !ZoomLevel
  , ieKind   :: !ComplexityKind
  , ieLabel  :: !String
  , ieAbCpu  :: !Int
  , ieCutCpu :: !Int
  , ieTrust  :: !TrustLevel
  } deriving (Eq, Show)

data ComplexityAnatomy = ComplexityAnatomy
  { caAbCost    :: !ResourceCost
  , caCutCost   :: !ResourceCost
  , caCutCount  :: !Int
  , caLeafCount :: !Int
  , caEvents    :: ![InsightEvent]
  } deriving (Eq, Show)

caZero :: ComplexityAnatomy
caZero = ComplexityAnatomy rcZero rcZero 0 0 []

caSeq :: ComplexityAnatomy -> ComplexityAnatomy -> ComplexityAnatomy
caSeq a b = ComplexityAnatomy
  { caAbCost    = rcSeq (caAbCost a) (caAbCost b)
  , caCutCost   = rcSeq (caCutCost a) (caCutCost b)
  , caCutCount  = caCutCount a + caCutCount b
  , caLeafCount = caLeafCount a + caLeafCount b
  , caEvents    = caEvents a ++ caEvents b
  }

filterZoom :: ZoomLevel -> [InsightEvent] -> [InsightEvent]
filterZoom maxZ = filter (\e -> zoomRank (ieZoom e) <= zoomRank maxZ)

newtype InsightM a = InsightM { runInsightM :: (a, ComplexityAnatomy) }
instance Functor InsightM where fmap f (InsightM (a, t)) = InsightM (f a, t)
instance Applicative InsightM where
  pure a = InsightM (a, caZero)
  InsightM (f, t1) <*> InsightM (a, t2) = InsightM (f a, caSeq t1 t2)
instance Monad InsightM where
  InsightM (a, t1) >>= k = let InsightM (b, t2) = k a in InsightM (b, caSeq t1 t2)

withInsight :: (forall r. op r -> ResourceM r) -> CutLibrary op -> (forall r. op r -> InsightM r)
withInsight hAb lib op =
  let (vAb, cAb) = runResourceM (hAb op)
  in case lib op of
       Nothing ->
         InsightM (vAb, ComplexityAnatomy cAb cAb 0 1
           [InsightEvent ZoomFullCert CertifiedLeaf "ab_initio_leaf" (rcCpuOps cAb) (rcCpuOps cAb) TrustAbInitio])
       Just (vCut, cCut, tag) ->
         InsightM (vCut, ComplexityAnatomy cAb cCut 1 0
           [InsightEvent ZoomBlackboard TheoremCut (ctName tag) (rcCpuOps cAb) (rcCpuOps cCut) (ctLevel tag)])

-- ---------------------------------------------------------------------------
-- 3e. Layer IIe: Human-Readable Drill-Down Proof Trees & JSON Export
-- ---------------------------------------------------------------------------

data ProofNode = ProofNode
  { pnId         :: !String
  , pnZoom       :: !ZoomLevel
  , pnKind       :: !ComplexityKind
  , pnTitle      :: !String
  , pnSummary    :: !String
  , pnDetail     :: !String
  , pnAbCpu      :: !Int
  , pnCutCpu     :: !Int
  , pnPeakMem    :: !Int
  , pnTrust      :: !TrustLevel
  , pnLeanFile   :: !(Maybe String)
  , pnLeanSymbol :: !(Maybe String)
  , pnChildren   :: ![ProofNode]
  } deriving (Eq, Show)

data ProofTrace = ProofTrace
  { ptId        :: !String
  , ptTitle     :: !String
  , ptDomain    :: !String
  , ptEngine    :: !String
  , ptStatement :: !String
  , ptResult    :: !String
  , ptElapsedMs :: !Int
  , ptAbCpu     :: !Int
  , ptCutCpu    :: !Int
  , ptPeakMem   :: !Int
  , ptLeanCert  :: !(Maybe String)
  , ptNodes     :: ![ProofNode]
  } deriving (Eq, Show)

-- | Writer monad accumulating hierarchical human-readable drill-down proof nodes.
newtype ProofInsightM a = ProofInsightM { runProofInsightM :: (a, [ProofNode]) }

instance Functor ProofInsightM where
  fmap f (ProofInsightM (a, ns)) = ProofInsightM (f a, ns)

instance Applicative ProofInsightM where
  pure a = ProofInsightM (a, [])
  ProofInsightM (f, n1) <*> ProofInsightM (a, n2) = ProofInsightM (f a, n1 ++ n2)

instance Monad ProofInsightM where
  ProofInsightM (a, n1) >>= k =
    let ProofInsightM (b, n2) = k a
    in ProofInsightM (b, n1 ++ n2)

emitProofNode :: ProofNode -> ProofInsightM ()
emitProofNode n = ProofInsightM ((), [n])

filterProofNodes :: ZoomLevel -> [ProofNode] -> [ProofNode]
filterProofNodes maxZ = go
  where
    go [] = []
    go (n:ns)
      | zoomRank (pnZoom n) <= zoomRank maxZ =
          n { pnChildren = go (pnChildren n) } : go ns
      | otherwise = go ns

renderProofTraceMd :: ZoomLevel -> ProofTrace -> String
renderProofTraceMd maxZ tr = unlines $
  [ "## " ++ ptTitle tr ++ " (" ++ ptEngine tr ++ ")"
  , ""
  , "- **Enonce** : " ++ ptStatement tr
  , "- **Resultat** : " ++ ptResult tr
  , "- **Ressources** : CPU ab-initio = " ++ show (ptAbCpu tr)
      ++ ", CPU coupe = " ++ show (ptCutCpu tr)
      ++ ", pic memoire = " ++ show (ptPeakMem tr)
      ++ ", temps = " ++ show (ptElapsedMs tr) ++ " ms"
  ]
  ++ maybe [] (\f -> ["- **Certificat Lean 4** : `" ++ f ++ "`"]) (ptLeanCert tr)
  ++ [""]
  ++ concatMap (renderNode 0) (filterProofNodes maxZ (ptNodes tr))
  where
    renderNode depth n =
      let ind = replicate (depth * 2) ' '
          zTag = case pnZoom n of
                   ZoomBlackboard -> "[Zoom 1: Tableau]"
                   ZoomLemmas     -> "[Zoom 2: Lemmes]"
                   ZoomFullCert   -> "[Zoom 3: Feuille]"
          leanRef = case (pnLeanFile n, pnLeanSymbol n) of
                      (Just f, Just s) -> " -> Lean: `" ++ f ++ "::" ++ s ++ "`"
                      (Just f, Nothing) -> " -> Lean: `" ++ f ++ "`"
                      _ -> ""
          header = ind ++ "- " ++ zTag ++ " **" ++ pnTitle n ++ "** : " ++ pnSummary n ++ leanRef
          detLine = if null (pnDetail n) || zoomRank maxZ < 2
                    then []
                    else [ind ++ "  > " ++ pnDetail n]
      in header : detLine ++ concatMap (renderNode (depth + 1)) (pnChildren n)

jsonEscape :: String -> String
jsonEscape s = "\"" ++ concatMap esc s ++ "\""
  where
    esc '"'  = "\\\""
    esc '\\' = "\\\\"
    esc '\n' = "\\n"
    esc '\r' = "\\r"
    esc '\t' = "\\t"
    esc c    = [c]

jsonMaybeStr :: Maybe String -> String
jsonMaybeStr Nothing  = "null"
jsonMaybeStr (Just s) = jsonEscape s

trustStr :: TrustLevel -> String
trustStr TrustAbInitio  = "abInitio"
trustStr TrustProvedLean = "provedLean"
trustStr TrustCitedLit  = "citedLit"

kindStr :: ComplexityKind -> String
kindStr InherentObstacle = "inherentObstacle"
kindStr TheoremCut       = "theoremCut"
kindStr CertifiedLeaf    = "certifiedLeaf"

proofNodeToJson :: ProofNode -> String
proofNodeToJson n =
  "{"
  ++ "\"id\":" ++ jsonEscape (pnId n)
  ++ ",\"zoom\":" ++ show (zoomRank (pnZoom n))
  ++ ",\"kind\":" ++ jsonEscape (kindStr (pnKind n))
  ++ ",\"title\":" ++ jsonEscape (pnTitle n)
  ++ ",\"summary\":" ++ jsonEscape (pnSummary n)
  ++ ",\"detail\":" ++ jsonEscape (pnDetail n)
  ++ ",\"ab_cpu\":" ++ show (pnAbCpu n)
  ++ ",\"cut_cpu\":" ++ show (pnCutCpu n)
  ++ ",\"peak_mem\":" ++ show (pnPeakMem n)
  ++ ",\"trust\":" ++ jsonEscape (trustStr (pnTrust n))
  ++ ",\"lean_file\":" ++ jsonMaybeStr (pnLeanFile n)
  ++ ",\"lean_symbol\":" ++ jsonMaybeStr (pnLeanSymbol n)
  ++ ",\"children\":[" ++ intercalate "," (map proofNodeToJson (pnChildren n)) ++ "]"
  ++ "}"

proofTraceToJson :: ProofTrace -> String
proofTraceToJson tr =
  "{"
  ++ "\"id\":" ++ jsonEscape (ptId tr)
  ++ ",\"title\":" ++ jsonEscape (ptTitle tr)
  ++ ",\"domain\":" ++ jsonEscape (ptDomain tr)
  ++ ",\"engine\":" ++ jsonEscape (ptEngine tr)
  ++ ",\"statement\":" ++ jsonEscape (ptStatement tr)
  ++ ",\"result\":" ++ jsonEscape (ptResult tr)
  ++ ",\"elapsed_ms\":" ++ show (ptElapsedMs tr)
  ++ ",\"ab_cpu\":" ++ show (ptAbCpu tr)
  ++ ",\"cut_cpu\":" ++ show (ptCutCpu tr)
  ++ ",\"peak_mem\":" ++ show (ptPeakMem tr)
  ++ ",\"lean_cert\":" ++ jsonMaybeStr (ptLeanCert tr)
  ++ ",\"nodes\":[" ++ intercalate "," (map proofNodeToJson (ptNodes tr)) ++ "]"
  ++ "}"

proofTracesToJson :: [ProofTrace] -> String
proofTracesToJson trs = "[" ++ intercalate ",\n" (map proofTraceToJson trs) ++ "]"

-- ---------------------------------------------------------------------------
-- 4. Quantitative McKinsey Decision Engine & TDA Persistence Barcode Witness
-- ---------------------------------------------------------------------------

data McKinseyDecision
  = ProvedTrue !Int
  | RefutedFalse !Int
  | Undecided !Int
  deriving (Eq, Show)

mckinseyDecide :: Int -> (Int -> Bool) -> (Int -> Bool) -> McKinseyDecision
mckinseyDecide budget indProver proRefuter = go 0
  where
    go !k
      | k > budget   = Undecided budget
      | indProver k  = ProvedTrue k
      | proRefuter k = RefutedFalse k
      | otherwise    = go (k + 1)

data BarcodeInterval = BarcodeInterval
  { biBirth :: !Int
  , biDeath :: !(Maybe Int)
  } deriving (Eq, Show)

barcodeDialecticaWitness :: String -> [BarcodeInterval] -> Calc
barcodeDialecticaWitness lbl bars =
  let maxEssBirth = maximum (0 : [ biBirth b | b <- bars, biDeath b == Nothing ])
      maxEphem    = maximum (0 : [ d - biBirth b | b <- bars, Just d <- [biDeath b] ])
  in calcShift maxEssBirth maxEphem lbl
