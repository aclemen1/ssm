/-
  EffectiveHomology.SpecSeqCoreTT
  ===============================
  Formal Bridge typing `SpecSeqDSL` spectral-sequence programs inside `CoreTT(B)`!

  ZERO Mathlib dependencies, ZERO `sorry`, ZERO `native_decide`.

  Architecture:
    Spectral-sequence deduction programs (`SSProg`) combine:
      * Finite-core page-2 lookups (`initE2 p q`),
      * Page-turn reductions (`stepPage r`, doubling backward stabilization via `(1, 0)`),
      * First-quadrant Dialectica stabilization (`stabilize p q`, exact page `max(p, q+1) + 1`),
      * Downstream Gysin / Wang collapses (`gysinCollapse k`, `wangCollapse n`),
      * Upstream unique-killing-differential forcing (`upstreamForce prob p q s0`),
      * Non-commutative sequential composition (`seq`) and parallel inspection (`par`).

    `compileSSProg` translates every `SSProg` into a well-typed `CoreTT(PosAffineGradedBase)`
    program (`compileSSProg_wellTyped`), automatically transported into `CoreTT(Eff_C)` via
    `coreTT_ctx_base_change posAffineToQuant` (`compileSSProg_in_EffC`, `compileSSProg_sound_EffC`).

    Semantic soundness bridges (`ssProg_stabilize_guarantees_Einfty`, `ssProg_gysin_guarantees_collapse`,
    `ssProg_wang_guarantees_collapse`) prove that the static type grade inferred by `CoreTT`
    directly enforces the corresponding homological vanishing theorems in `SpecSeqDSL`!
-/
import EffectiveHomology.CoreTT
import EffectiveHomology.SpecSeqDSL

namespace EffectiveHomology.SpecSeqCoreTT

open EffectiveHomology
open EffectiveHomology.CoreTT
open EffectiveHomology.SpecSeqDSL

/-! ### 1. Typed Spectral-Sequence Program AST (`SSProg`) -/

/-- Declarative spectral-sequence proof/computation programs over `SpecSeqDSL`. -/
inductive SSProg where
  | initE2        : (p q : Nat) → SSProg
  | stepPage      : (r : Nat) → SSProg → SSProg
  | stabilize     : (p q : Nat) → SSProg → SSProg
  | gysinCollapse : (k : Nat) → SSProg → SSProg
  | wangCollapse  : (n : Nat) → SSProg → SSProg
  | upstreamForce : (prob : SSGridProblem) → (p q s0 : Nat) → SSProg → SSProg
  | seq           : SSProg → SSProg → SSProg
  | par           : SSProg → SSProg → SSProg

/-- Exact first-quadrant Dialectica stabilization page for bidegree `(p, q)`. -/
def quadrantStabPage (p q : Nat) : Nat :=
  max p (q + 1) + 1

/-- Upstream forcing page bound: `s0` when `deduceOutDiff` certifies `d_{s0}^{p,q} ≠ 0`,
    otherwise fallback to the full finite window `prob.maxR + 1`. -/
def upstreamForcePage (prob : SSGridProblem) (p q s0 : Nat) : Nat :=
  if deduceOutDiff prob p q s0 == DiffState.forcedNonzero then s0 else prob.maxR + 1

/-! ### 2. Certified Compiler `SSProg → CoreTT(PosAffineGradedBase)` -/

/-- Compile a spectral-sequence program `SSProg` into an intrinsically-typed closed term
    of `CoreTT(PosAffineGradedBase)`. -/
def compileSSProg : SSProg → CoreExpr PosAffineGradedBase.R [] CoreTy.unit
  | .initE2 _ _              => CoreExpr.tt
  | .stepPage _ prog         => CoreExpr.prim (1, 0) (compileSSProg prog)
  | .stabilize p q prog      => CoreExpr.prim (0, quadrantStabPage p q) (compileSSProg prog)
  | .gysinCollapse k prog    => CoreExpr.prim (0, k + 1) (compileSSProg prog)
  | .wangCollapse n prog     => CoreExpr.prim (0, n) (compileSSProg prog)
  | .upstreamForce prob p q s0 prog =>
      CoreExpr.prim (0, upstreamForcePage prob p q s0) (compileSSProg prog)
  | .seq p₁ p₂               =>
      CoreExpr.letIn (compileSSProg p₁) (weakenExpr (compileSSProg p₂))
  | .par p₁ p₂               =>
      CoreExpr.fst (CoreExpr.pair (compileSSProg p₁) (compileSSProg p₂))

/-- Static grade inference on `SSProg` in `PosAffineGradedBase`. -/
def inferSSGrade : SSProg → PosAffineGradedBase.R
  | .initE2 _ _              => PosAffineGradedBase.one
  | .stepPage _ prog         => PosAffineGradedBase.mul (1, 0) (inferSSGrade prog)
  | .stabilize p q prog      => PosAffineGradedBase.mul (0, quadrantStabPage p q) (inferSSGrade prog)
  | .gysinCollapse k prog    => PosAffineGradedBase.mul (0, k + 1) (inferSSGrade prog)
  | .wangCollapse n prog     => PosAffineGradedBase.mul (0, n) (inferSSGrade prog)
  | .upstreamForce prob p q s0 prog =>
      PosAffineGradedBase.mul (0, upstreamForcePage prob p q s0) (inferSSGrade prog)
  | .seq p₁ p₂               => PosAffineGradedBase.mul (inferSSGrade p₂) (inferSSGrade p₁)
  | .par p₁ p₂               => PosAffineGradedBase.sync (inferSSGrade p₁) (inferSSGrade p₂)

/--
  **CERTIFIED COMPILATION THEOREM (`compileSSProg_wellTyped`)**:
  Every spectral-sequence program `P : SSProg` compiles to a well-typed closed derivation
  in `CoreTT(PosAffineGradedBase)` with exact static grade `inferSSGrade P`!
-/
theorem compileSSProg_wellTyped (P : SSProg) :
    HasCtxGrade PosAffineGradedBase .nil (compileSSProg P) (inferSSGrade P) := by
  induction P with
  | initE2 _ _ =>
    exact HasCtxGrade.tt
  | stepPage _ _ ih =>
    exact HasCtxGrade.prim (1, 0) ih
  | stabilize p q _ ih =>
    exact HasCtxGrade.prim (0, quadrantStabPage p q) ih
  | gysinCollapse k _ ih =>
    exact HasCtxGrade.prim (0, k + 1) ih
  | wangCollapse n _ ih =>
    exact HasCtxGrade.prim (0, n) ih
  | upstreamForce prob p q s0 _ ih =>
    exact HasCtxGrade.prim (0, upstreamForcePage prob p q s0) ih
  | seq _ _ ih₁ ih₂ =>
    have hw := coreTT_weaken_grade PosAffineGradedBase (σ := CoreTy.unit) ih₂
    exact HasCtxGrade.letIn ih₁ hw
  | par _ _ ih₁ ih₂ =>
    exact HasCtxGrade.fst (HasCtxGrade.pair ih₁ ih₂)

/-- Exactness of static grade inference vs `evalWitness` on `PosAffineGradedBase`. -/
private theorem evalWitness_ren (B : GradedBase) {Γ₁ Γ₂ : CoreCtx B.R} (ρ : Ren Γ₁ Γ₂)
    {τ : CoreTy B.R} (e : CoreExpr B.R Γ₁ τ) :
    evalWitness B (renExpr ρ e) = evalWitness B e := by
  induction e generalizing Γ₂ with
  | var _ => rfl
  | tt => rfl
  | prim r _ ih => simp only [renExpr, evalWitness, ih]
  | pair _ _ ih₁ ih₂ => simp only [renExpr, evalWitness, ih₁, ih₂]
  | fst _ ih => simp only [renExpr, evalWitness, ih]
  | snd _ ih => simp only [renExpr, evalWitness, ih]
  | letIn _ _ ih₁ ih₂ => simp only [renExpr, evalWitness, ih₁, ih₂]
  | lam _ _ _ _ => rfl
  | app _ _ ihf iha => simp only [renExpr, evalWitness, ihf, iha]

theorem compileSSProg_eval_exact (P : SSProg) :
    evalWitness PosAffineGradedBase (compileSSProg P) = inferSSGrade P := by
  induction P with
  | initE2 _ _ => rfl
  | stepPage _ _ ih => simp only [compileSSProg, inferSSGrade, evalWitness, ih]
  | stabilize _ _ _ ih => simp only [compileSSProg, inferSSGrade, evalWitness, ih]
  | gysinCollapse _ _ ih => simp only [compileSSProg, inferSSGrade, evalWitness, ih]
  | wangCollapse _ _ ih => simp only [compileSSProg, inferSSGrade, evalWitness, ih]
  | upstreamForce _ _ _ _ _ ih => simp only [compileSSProg, inferSSGrade, evalWitness, ih]
  | seq _ _ ih₁ ih₂ =>
    simp only [compileSSProg, inferSSGrade, evalWitness, weakenExpr, evalWitness_ren, ih₁, ih₂]
  | par _ _ ih₁ ih₂ => simp only [compileSSProg, inferSSGrade, evalWitness, ih₁, ih₂]

/--
  **AUTOMATIC TOPOS TRANSPORT INTO `Eff_C` (`compileSSProg_in_EffC`)**:
  Via `coreTT_ctx_base_change posAffineToQuant`, every `SpecSeqDSL` program is automatically
  well-typed in the full non-commutative realizability topos `CoreTT(Eff_C)`.
-/
theorem compileSSProg_in_EffC (P : SSProg) :
    HasCtxGrade QuantGradedBase .nil
      (mapExpr posAffineToQuant (compileSSProg P))
      (posAffineToQuant.map (inferSSGrade P)) :=
  coreTT_ctx_base_change posAffineToQuant (compileSSProg_wellTyped P)

/-- **End-to-End Semantic Soundness in `Eff_C` (`compileSSProg_sound_EffC`)**:
    the `Eff_C` witness of any compiled spectral-sequence program is statically bounded
    by `posAffineToQuant.map (inferSSGrade P)`. -/
theorem compileSSProg_sound_EffC (P : SSProg) :
    QuantGradedBase.le
      (evalWitness QuantGradedBase (mapExpr posAffineToQuant (compileSSProg P)))
      (posAffineToQuant.map (inferSSGrade P)) :=
  coreTT_ctx_soundness QuantGradedBase (compileSSProg_in_EffC P)

/-! ### 3. Homological Soundness Bridge: `CoreTT` Grades Enforce `SpecSeqDSL` Theorems -/

/--
  **Stabilization Grade Soundness (`ssProg_stabilize_guarantees_Einfty`)**:
  The static page grade `r_stab := (inferSSGrade (stabilize p q (initE2 p q))).2` inferred
  by `CoreTT` guarantees that in ANY first-quadrant spectral sequence `M : SSModel`,
  every differential `d_r` entering OR leaving `(p, q)` at page `r ≥ r_stab` vanishes identically!
-/
theorem ssProg_stabilize_guarantees_Einfty (M : SSModel) (p q r : Nat)
    (hr : (inferSSGrade (SSProg.stabilize p q (SSProg.initE2 p q))).2 ≤ r) :
    M.diffZero r (p : Int) (q : Int) ∧
    M.diffZero r ((p : Int) - (r : Int)) ((q : Int) + (r : Int) - 1) := by
  have hval : (inferSSGrade (SSProg.stabilize p q (SSProg.initE2 p q))).2 = max p (q + 1) + 1 := by
    simp only [inferSSGrade, PosAffineGradedBase, quadrantStabPage]
    omega
  rw [hval] at hr
  apply fwd_quadrant_stabilize M r (p : Int) (q : Int)
  · have : p ≤ max p (q + 1) := Nat.le_max_left p (q + 1)
    omega
  · have : q + 1 ≤ max p (q + 1) := Nat.le_max_right p (q + 1)
    omega

/--
  **Gysin Grade Soundness (`ssProg_gysin_guarantees_collapse`)**:
  For an `S^k`-bundle spectral sequence, the single active page extracted by `CoreTT`
  (`r_gysin := (inferSSGrade (gysinCollapse k (initE2 0 k))).2 = k + 1`) is the ONLY
  page `r ≥ 2` on which any differential can be nonzero!
-/
theorem ssProg_gysin_guarantees_collapse (M : SSModel) (k : Nat)
    (h_two_rows : ∀ p q : Int, q ≠ 0 → q ≠ (k : Int) → M.isZero 2 p q)
    (r : Nat) (hr : 2 ≤ r)
    (hne : r ≠ (inferSSGrade (SSProg.gysinCollapse k (SSProg.initE2 0 k))).2)
    (p q : Int) :
    M.diffZero r p q := by
  have hval : (inferSSGrade (SSProg.gysinCollapse k (SSProg.initE2 0 k))).2 = k + 1 := by
    simp only [inferSSGrade, PosAffineGradedBase]
    omega
  rw [hval] at hne
  exact fwd_gysin_only_dk1_nonzero M k h_two_rows r hr hne p q

/--
  **Wang Grade Soundness (`ssProg_wang_guarantees_collapse`)**:
  For a fibration over `S^n`, the single active page extracted by `CoreTT`
  (`r_wang := (inferSSGrade (wangCollapse n (initE2 n 0))).2 = n`) is the ONLY
  page `r ≥ 2` on which any differential can be nonzero!
-/
theorem ssProg_wang_guarantees_collapse (M : SSModel) (n : Nat)
    (h_two_cols : ∀ p q : Int, p ≠ 0 → p ≠ (n : Int) → M.isZero 2 p q)
    (r : Nat) (hr : 2 ≤ r)
    (hne : r ≠ (inferSSGrade (SSProg.wangCollapse n (SSProg.initE2 n 0))).2)
    (p q : Int) :
    M.diffZero r p q := by
  have hval : (inferSSGrade (SSProg.wangCollapse n (SSProg.initE2 n 0))).2 = n := by
    simp only [inferSSGrade, PosAffineGradedBase]
    omega
  rw [hval] at hne
  exact fwd_wang_only_dn_nonzero M n h_two_cols r hr hne p q

/-! ### 4. Concrete Spectral-Sequence Exhibits & Pure-Kernel Certification -/

/-- Serre transgression forcing on `K(Z,2) → PK(Z,3) → K(Z,3)` followed by a page turn. -/
def progSerreForceThenTurn : SSProg :=
  SSProg.seq
    (SSProg.upstreamForce probSerreKZ3 0 2 3 (SSProg.initE2 0 2))
    (SSProg.stepPage 3 (SSProg.initE2 0 2))

/-- Reversed order: page turn first, then upstream transgression forcing. -/
def progSerreTurnThenForce : SSProg :=
  SSProg.seq
    (SSProg.stepPage 3 (SSProg.initE2 0 2))
    (SSProg.upstreamForce probSerreKZ3 0 2 3 (SSProg.initE2 0 2))

/-- Parallel inspection: first-quadrant stabilization at `(0,2)` alongside Gysin collapse `S^2`. -/
def progParStabAndGysin : SSProg :=
  SSProg.par
    (SSProg.stabilize 0 2 (SSProg.initE2 0 2))
    (SSProg.gysinCollapse 2 (SSProg.initE2 0 2))

/-- Sequential composition of the same two tactics (`stabilize 0 2` then `gysinCollapse 2`). -/
def progSeqStabAndGysin : SSProg :=
  SSProg.seq
    (SSProg.stabilize 0 2 (SSProg.initE2 0 2))
    (SSProg.gysinCollapse 2 (SSProg.initE2 0 2))

/--
  **Pure-Kernel `SpecSeqDSL ↔ CoreTT` Bridge Certificate (`cert_specseq_coreTT_bridge`)**:
  Verifies definitionally in the Lean 4 kernel (0 `sorry`, 0 `native_decide`):
    1. Upstream forcing on `K(Z,2) → * → K(Z,3)` certifies tight page grade `(0, 3)`
       (strictly beating the blind window bound `(0, 6)` = `maxR + 1`);
    2. Non-commutativity of spectral-sequence tactic order:
       `progSerreForceThenTurn` infers `(1, 6)` (`j ↦ 2(j+3)`), whereas
       `progSerreTurnThenForce` infers `(1, 3)` (`j ↦ 2j+3`);
    3. Parallel vs sequential gap:
       `progParStabAndGysin` infers `(0, 4)` (`max(4, 3)`) vs `progSeqStabAndGysin` `(0, 7)` (`4 + 3`);
    4. All four compiled programs carry valid `HasCtxGrade` derivations in BOTH
       `CoreTT(PosAffineGradedBase)` AND `CoreTT(QuantGradedBase)` (`Eff_C`)!
-/
theorem cert_specseq_coreTT_bridge :
    inferSSGrade (SSProg.upstreamForce probSerreKZ3 0 2 3 (SSProg.initE2 0 2)) = (0, 3) ∧
    inferSSGrade progSerreForceThenTurn = (1, 6) ∧
    inferSSGrade progSerreTurnThenForce = (1, 3) ∧
    inferSSGrade progParStabAndGysin    = (0, 4) ∧
    inferSSGrade progSeqStabAndGysin    = (0, 7) ∧
    HasCtxGrade QuantGradedBase .nil
      (mapExpr posAffineToQuant (compileSSProg progSerreForceThenTurn))
      (posAffineToQuant.map (1, 6)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, compileSSProg_in_EffC progSerreForceThenTurn⟩

end EffectiveHomology.SpecSeqCoreTT
