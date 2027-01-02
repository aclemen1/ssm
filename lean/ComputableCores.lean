/-
  ComputableCores — Reusable Lean 4 Core Library
  ==============================================
  Domain-agnostic foundation for *Computable Cores: A Dialectica Theory of
  Effective Mathematics* (Alain Clement, Universite de Lausanne).

  Import `ComputableCores` to build your own effective mathematical instance
  (abelian or non-abelian) without pulling in topology-specific certificates:
    * `EffectiveHomology.Calculation`        — Stabilization monoid (C, |>, bot)
    * `EffectiveHomology.RelativeMonad`      — Dialectica & relative monads
    * `EffectiveHomology.UniversalCore`      — Hyland Eff_C, Dial (-)^perp, Ind_C/Pro_C,
                                               non-abelian group extensions, constructive Konig
    * `EffectiveHomology.MonadStack`         — Beck distributive laws, Graded/Indexed, FreeEff
    * `EffectiveHomology.ComplexityHandler`  — Cost & bilateral [lo, hi] complexity handlers
    * `EffectiveHomology.ProMittagLeffler`   — Abelian Pro_C(Omega) & lim^1 = 0
    * `EffectiveHomology.ProofMiningBridge`  — Dialectica / Tao-Kohlenbach proof mining bridge
    * `EffectiveHomology.UniversalDiscoveries` — Non-abelian subnormal towers, double-exp Dehn,
                                                 constructive Tao-Kohlenbach, quantitative McKinsey,
                                                 TDA persistence exact lifetime law
-/
import EffectiveHomology.Calculation
import EffectiveHomology.RelativeMonad
import EffectiveHomology.UniversalCore
import EffectiveHomology.DialCore
import EffectiveHomology.CoreTT
import EffectiveHomology.MonadStack
import EffectiveHomology.ComplexityHandler
import EffectiveHomology.AsymptoticHandler
import EffectiveHomology.CutShortcut
import EffectiveHomology.InsightHandler
import EffectiveHomology.ProofProseHandler
import EffectiveHomology.SpecSeqDSL
import EffectiveHomology.SpecSeqCoreTT
import EffectiveHomology.ProMittagLeffler
import EffectiveHomology.ProofMiningBridge
import EffectiveHomology.UniversalDiscoveries
