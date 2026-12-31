{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}

{-|
Module      : SSM.UniversalCore
Description : Abelian-agnostic universal core (Layers I-III):
              quantitative stabilization monoid (C, |>, bot), Dialectica lenses
              & linear negation (-)^perp, agnostic relative monad, universal
              non-abelian Ind_C / Pro_C witnesses, constructive Konig's Lemma,
              and plug-and-play algebraic effect handlers (pure / cost / bracket).

Mirrors `lean/EffectiveHomology/UniversalCore.lean` in executable Haskell with
ZERO abelian, linear, or additive assumptions.
-}
module SSM.UniversalCore
  ( -- * Layer I: Quantitative stabilization monoid (C, |>, bot)
    Calc (..)
  , calcBotU
  , calcShift
  , calcExtCompU
  , calcSyncU
    -- * Layer I: Dialectica lenses & linear negation (-)^perp
  , DialLens (..)
  , dialId
  , dialComp
  , SimpleLens
  , perpSimple
    -- * Layer II: Agnostic Dialectica Relative Monad
  , DialRelM (..)
  , drPure
  , drBind
  , drTrack
    -- * Layer II: Non-abelian Ind_C (pair equalization) & Pro_C (Mittag-Leffler)
  , SetDirectSystem (..)
  , sdsMapTo
  , checkSetCalc
  , SetInverseSystem (..)
  , sisProjTo
  , checkSetMLCalc
  , konigThresholds
  , konigBranch
    -- * Layer III: Agnostic plug-and-play cost & complexity bracket handlers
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
  ) where

import Data.List (nub)
import SSM.MonadStack (FreeEff (..), evalFreeEff)

-- ---------------------------------------------------------------------------
-- 1. Layer I: Quantitative stabilization monoid (C, |>, bot)
-- ---------------------------------------------------------------------------

-- | Stabilization witness sigma = (alpha, beta) in C.
--   Unlike an affine-only summary, `calcAlpha` and `calcBeta` are arbitrary
--   monotone functions Int -> Int (covering linear, cubic, exponential Dehn
--   bounds, tree lookahead, metastability moduli, and Grobner degree bounds).
data Calc = Calc
  { calcAlpha :: Int -> Int
  , calcBeta  :: Int -> Int
  , calcLabel :: !String
  }

instance Show Calc where
  show c = calcLabel c

calcBotU :: Calc
calcBotU = Calc id id "bot"

calcShift :: Int -> Int -> String -> Calc
calcShift a b lbl = Calc (\i -> max i a) (\j -> j + b) lbl

-- | Non-commutative sequential composition: beta = beta_1 o beta_2.
calcExtCompU :: Calc -> Calc -> Calc
calcExtCompU s1 s2 = Calc
  { calcAlpha = \i -> max (calcAlpha s1 i) (calcAlpha s2 i)
  , calcBeta  = calcBeta s1 . calcBeta s2
  , calcLabel = "(" ++ calcLabel s1 ++ " |> " ++ calcLabel s2 ++ ")"
  }

-- | Naive parallel synchronization: beta = max(beta_1, beta_2).
calcSyncU :: Calc -> Calc -> Calc
calcSyncU s1 s2 = Calc
  { calcAlpha = \i -> max (calcAlpha s1 i) (calcAlpha s2 i)
  , calcBeta  = \j -> max (calcBeta s1 j) (calcBeta s2 j)
  , calcLabel = "(" ++ calcLabel s1 ++ " v " ++ calcLabel s2 ++ ")"
  }

-- ---------------------------------------------------------------------------
-- 2. Layer I: Dialectica lenses & linear negation (-)^perp
-- ---------------------------------------------------------------------------

-- | Morphism (lens) in Dial: forward prover map uA -> uB,
--   contravariant adversary map uA -> xB -> xA.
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

-- | State-independent (simple) lens on symmetric games (A, A).
type SimpleLens a b = (a -> b, b -> a)

-- | Dialectica linear negation (-)^perp swaps forward and backward channels,
--   strictly reversing composition order: perp (g . f) == perp f . perp g.
perpSimple :: SimpleLens a b -> SimpleLens b a
perpSimple (f, b) = (b, f)

-- ---------------------------------------------------------------------------
-- 3. Layer II: Canonical Agnostic Dialectica Relative Monad
-- ---------------------------------------------------------------------------

-- | Canonical relative monad T(c) = J(c) x C on any core inclusion J : Omega -> Type.
data DialRelM a = DialRelM
  { drVal   :: a
  , drBound :: Calc
  }

drPure :: a -> DialRelM a
drPure a = DialRelM a calcBotU

drBind :: DialRelM a -> (a -> DialRelM b) -> DialRelM b
drBind (DialRelM a s1) k =
  let DialRelM b s2 = k a
  in DialRelM b (calcExtCompU s2 s1)

drTrack :: Calc -> a -> DialRelM a
drTrack s a = DialRelM a s

-- ---------------------------------------------------------------------------
-- 4. Layer II: Non-Abelian Ind_C (pair equalization) & Pro_C (Mittag-Leffler)
-- ---------------------------------------------------------------------------

-- | Sequential direct system of finite sets (NO zero element, NO addition!).
data SetDirectSystem a = SetDirectSystem
  { sdsName :: !String
  , sdsObj  :: Int -> [a]
  , sdsMap  :: Int -> a -> a   -- ^ transition phi_n : A_n -> A_{n+1}
  }

sdsMapTo :: SetDirectSystem a -> Int -> Int -> a -> a
sdsMapTo sys j k x
  | k <= j    = x
  | otherwise = sdsMapTo sys (j + 1) k (sdsMap sys j x)

-- | Exhaustively verify universal non-abelian `IsSetCalc(A, sigma)` up to `maxStage`.
--   Checks BOTH:
--     (E) Prover epimorphism: every x in A_m merges with some y in A_j (j >= alpha(i))
--         at some stage k <= maxStage.
--     (K) Adversary pair equalization: for every j and x, y in A_j, if they equalize
--         at some m <= maxStage then they ALREADY equalize at k = beta(j).
--   Returns (allPassed, list of (j, x, y, m) counterexamples to (K)).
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

-- | Sequential inverse system of finite sets P_0 <- P_1 <- ... (NO group structure!).
data SetInverseSystem a = SetInverseSystem
  { sisName :: !String
  , sisObj  :: Int -> [a]
  , sisProj :: Int -> a -> a   -- ^ projection pi_n : P_{n+1} -> P_n
  }

sisProjTo :: SetInverseSystem a -> Int -> Int -> a -> a
sisProjTo sys j k x
  | k <= j    = x
  | otherwise = sisProjTo sys j (k - 1) (sisProj sys (k - 1) x)

-- | Exhaustively verify non-abelian quantitative Mittag-Leffler `IsSetMLCalc(P, sigma)`
--   up to `maxStage`: im(pi_{j, beta(j)}) == im(pi_{j, m}) for all beta(j) <= m <= maxStage.
checkSetMLCalc :: Eq a => SetInverseSystem a -> Calc -> Int -> Bool
checkSetMLCalc sys sig maxStage = and
  [ let k   = calcBeta sig j
        imK = nub [ sisProjTo sys j k x | x <- sisObj sys k ]
        imM = nub [ sisProjTo sys j m x | x <- sisObj sys m ]
    in length imK == length imM && all (`elem` imM) imK
  | j <- [0 .. maxStage]
  , let k = calcBeta sig j
  , k <= maxStage
  , m <- [k .. maxStage]
  ]

-- | Strictly increasing lifting thresholds K(0) = beta(0), K(n+1) = max(K(n)+1, beta(n+1))
--   matching `konigK` in `UniversalCore.lean`.
konigThresholds :: (Int -> Int) -> Int -> Int
konigThresholds beta = go
  where
    go 0 = beta 0
    go n = max (go (n - 1) + 1) (beta n)

-- | Constructive Quantitative Konig's Lemma (`ml_constructive_konig`):
--   given a Mittag-Leffler witness `beta`, an inhabitant `v0 in P_{beta(0)}`,
--   and a target depth `depth`, explicitly constructs a coherent branch
--   [x_0, x_1, ..., x_depth] with x_n in P_n and pi_n(x_{n+1}) == x_n.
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
                -- By Mittag-Leffler at level n (kn >= beta n, kn1 >= kn),
                -- tgt in im(pi_{n, kn}) = im(pi_{n, kn1}), so a lift v_{n+1} exists!
                lifts = [ u | u <- sisObj sys kn1, sisProjTo sys n kn1 u == tgt ]
            in case lifts of
                 (vn1 : _) -> vn : buildV (n + 1) vn1
                 [] -> error ("konigBranch: Mittag-Leffler violated at level " ++ show n)
  in [ sisProjTo sys n (ks !! n) vn | (n, vn) <- zip [0 .. depth] vs ]

-- ---------------------------------------------------------------------------
-- 5. Layer III: Plug-and-Play Handlers (Pure / Cost / Bilateral Bracket)
-- ---------------------------------------------------------------------------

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

instance Functor CostM where
  fmap f (CostM (a, c)) = CostM (f a, c)

instance Applicative CostM where
  pure a = CostM (a, uCostZero)
  CostM (f, c1) <*> CostM (a, c2) = CostM (f a, uCostAdd c1 c2)

instance Monad CostM where
  CostM (a, c1) >>= k =
    let CostM (b, c2) = k a
    in CostM (b, uCostAdd c1 c2)

newtype BracketM a = BracketM { runBracketM :: (a, UniversalBracket) }

instance Functor BracketM where
  fmap f (BracketM (a, b)) = BracketM (f a, b)

instance Applicative BracketM where
  pure a = BracketM (a, uBracketZero)
  BracketM (f, b1) <*> BracketM (a, b2) = BracketM (f a, uBracketAdd b1 b2)

instance Monad BracketM where
  BracketM (a, b1) >>= k =
    let BracketM (b, b2) = k a
    in BracketM (b, uBracketAdd b1 b2)

-- | Identity monad for pure execution handler (zero cost overhead).
newtype PureM a = PureM { runPureM :: a }

instance Functor PureM where
  fmap f (PureM a) = PureM (f a)

instance Applicative PureM where
  pure = PureM
  PureM f <*> PureM a = PureM (f a)

instance Monad PureM where
  PureM a >>= k = k a

-- | Three plug-and-play handlers interpreting the EXACT SAME `FreeEff op` syntax.
data HandlerTriple op = HandlerTriple
  { hPure    :: forall r. op r -> PureM r
  , hCost    :: forall r. op r -> CostM r
  , hBracket :: forall r. op r -> BracketM r
  }

-- | Run a single agnostic `FreeEff op a` program through all 3 handlers,
--   verifying that all three return the IDENTICAL mathematical value `a`
--   and that `ucSteps` lies inside the certified `[ubLoSteps, ubHiSteps]` bracket!
runWithAllHandlers :: Eq a => HandlerTriple op -> FreeEff op a -> (a, UniversalCost, UniversalBracket, Bool)
runWithAllHandlers ht prog =
  let aPure            = runPureM (evalFreeEff (hPure ht) prog)
      (aCost, cost)    = runCostM (evalFreeEff (hCost ht) prog)
      (aBrk,  bracket) = runBracketM (evalFreeEff (hBracket ht) prog)
      sameRes          = (aPure == aCost) && (aPure == aBrk)
      inBracket        = ubLoSteps bracket <= ucSteps cost && ucSteps cost <= ubHiSteps bracket
  in (aPure, cost, bracket, sameRes && inBracket)

-- ---------------------------------------------------------------------------
-- 4. On-the-Fly Proof Authoring Handler (h_prose / Certified Literate Math)
-- ---------------------------------------------------------------------------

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

proseStep :: String -> String -> String -> String -> a -> ProseM a
proseStep title claim just tag val =
  ProseM (val, [ProofStep title claim just tag])

data HandlerQuad op = HandlerQuad
  { hqPure    :: forall r. op r -> PureM r
  , hqCost    :: forall r. op r -> CostM r
  , hqBracket :: forall r. op r -> BracketM r
  , hqProse   :: forall r. op r -> ProseM r
  }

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

renderLatexProof :: String -> String -> ProofDoc -> String -> String
renderLatexProof propTitle statement steps conclusion = unlines $
  [ "% Auto-generated on the fly by ComputableCores.h_prose (zero manual editing)"
  , "\\begin{proposition}[" ++ propTitle ++ "]"
  , statement
  , "\\end{proposition}"
  , "\\begin{proof}"
  , "\\begin{enumerate}"
  ]
  ++ map renderStep steps
  ++ [ "\\end{enumerate}"
     , conclusion
     , "\\end{proof}"
     ]
  where
    renderStep st =
      "  \\item \\textbf{" ++ psTitle st ++ "} (\\texttt{" ++ escapeTag (psWitnessTag st) ++ "}): "
      ++ psClaim st ++ " \\emph{" ++ psJustification st ++ "}"
    escapeTag = concatMap (\c -> if c == '_' then "\\_" else [c])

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
