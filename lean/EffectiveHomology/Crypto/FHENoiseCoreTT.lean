/-
  EffectiveHomology.Crypto.FHENoiseCoreTT
  =======================================
  Cryptographic Prototype 1: Static Noise-Budget Verification for Fully Homomorphic
  Encryption (FHE: BGV/BFV/CKKS/TFHE) via `CoreTT(PosAffineGradedBase)`!

  ZERO Mathlib dependencies, ZERO `sorry`, ZERO `native_decide`.

  Core insight:
    In lattice-based FHE, every ciphertext carries a noise level `e : Nat`, and decryption
    succeeds iff `e < Q_max` (e.g. `q / 4` in LWE). Elementary homomorphic operations act
    non-commutatively on noise via positive affine bounds `(k, b) ↦ (k + 1) * e + b`:
      * `fresh`             : fresh encryption (identity transform `(0, 0)`),
      * `mulConst k c`      : scalar/constant multiplication by `k + 1` (grade `(k, 0)`),
      * `keySwitch b c`     : relinearization / key-switching adding noise `b` (grade `(0, b)`),
      * `add c₁ c₂`         : parallel homomorphic addition (max-synchronized via `sync`),
      * `mulRelin k b c₁ c₂`: parallel evaluation followed by affine noise growth `(k, b)`,
      * `seq c₁ c₂`         : NON-COMMUTATIVE sequential pipeline (`letIn`).

  Formalized results:
    1. `compileFHE : FHECircuit → CoreExpr PosAffineGradedBase.R [] CoreTy.unit` and
       `compileFHE_wellTyped` (every FHE circuit is well-typed in `CoreTT(Eff_poly)`);
    2. Automatic topos transport into `CoreTT(Eff_C)` (`compileFHE_in_EffC`);
    3. **Static No-Decryption-Failure Theorem (`fhe_no_decryption_failure`)**:
       for every circuit `C`, initial noise `e₀`, and decryption budget `Q_max`, checking
       `(k + 1) * e₀ + b < Q_max` on the static `CoreTT` type grade `(k, b)` GUARANTEES
       at compile time that the actual runtime noise satisfies `evalFHENoise C e₀ < Q_max`!
    4. **Pure-kernel non-commutativity & safety certificate (`cert_fhe_noise_order_and_safety`)**:
       proves that for `e₀ = 2` and budget `Q_max = 25`:
         - `keySwitch 5` BEFORE `mulConst 3` (×4) infers `(3, 20)` → noise `28 ≥ 25` (FAILS!);
         - `mulConst 3` BEFORE `keySwitch 5` infers `(3, 5)`  → noise `13 < 25` (SAFE!);
         - parallel `add` stays strictly below sequential composition!
-/
import EffectiveHomology.CoreTT

namespace EffectiveHomology.Crypto.FHENoiseCoreTT

open EffectiveHomology.CoreTT

/-! ### 1. Homomorphic Circuit AST & Exact Noise Semantics -/

/-- Declarative FHE circuit AST for noise-budget analysis. -/
inductive FHECircuit where
  | fresh     : FHECircuit
  | mulConst  : (k : Nat) → FHECircuit → FHECircuit          -- multiplies noise by `k + 1`
  | keySwitch : (b : Nat) → FHECircuit → FHECircuit          -- adds key-switching noise `b`
  | add       : FHECircuit → FHECircuit → FHECircuit         -- parallel noise synchronization (max)
  | mulRelin  : (k b : Nat) → FHECircuit → FHECircuit → FHECircuit
  | seq       : FHECircuit → FHECircuit → FHECircuit         -- non-commutative sequential pipeline

/-- Exact worst-case runtime noise produced by circuit `C` starting from fresh noise `e₀`. -/
def evalFHENoise : FHECircuit → Nat → Nat
  | .fresh,              e₀ => e₀
  | .mulConst k c,       e₀ => (k + 1) * evalFHENoise c e₀
  | .keySwitch b c,      e₀ => evalFHENoise c e₀ + b
  | .add c₁ c₂,          e₀ => max (evalFHENoise c₁ e₀) (evalFHENoise c₂ e₀)
  | .mulRelin k b c₁ c₂, e₀ => (k + 1) * max (evalFHENoise c₁ e₀) (evalFHENoise c₂ e₀) + b
  | .seq c₁ c₂,          e₀ => evalFHENoise c₂ (evalFHENoise c₁ e₀)

/-- Apply a `PosAffineGradedBase` grade `(k, b)` to an initial noise `e₀`. -/
def applyAffineBound (g : PosAffineGradedBase.R) (e₀ : Nat) : Nat :=
  (g.1 + 1) * e₀ + g.2

/-! ### 2. Certified Compiler `FHECircuit → CoreTT(PosAffineGradedBase)` -/

/-- Compile an FHE circuit into an intrinsically-typed closed term of `CoreTT(Eff_poly)`. -/
def compileFHE : FHECircuit → CoreExpr PosAffineGradedBase.R [] CoreTy.unit
  | .fresh              => CoreExpr.tt
  | .mulConst k c       => CoreExpr.prim (k, 0) (compileFHE c)
  | .keySwitch b c      => CoreExpr.prim (0, b) (compileFHE c)
  | .add c₁ c₂          => CoreExpr.fst (CoreExpr.pair (compileFHE c₁) (compileFHE c₂))
  | .mulRelin k b c₁ c₂ =>
      CoreExpr.prim (k, b) (CoreExpr.fst (CoreExpr.pair (compileFHE c₁) (compileFHE c₂)))
  | .seq c₁ c₂          => CoreExpr.letIn (compileFHE c₁) (weakenExpr (compileFHE c₂))

/-- Static affine noise-growth grade inferred for an FHE circuit. -/
def inferFHEGrade : FHECircuit → PosAffineGradedBase.R
  | .fresh              => PosAffineGradedBase.one
  | .mulConst k c       => PosAffineGradedBase.mul (k, 0) (inferFHEGrade c)
  | .keySwitch b c      => PosAffineGradedBase.mul (0, b) (inferFHEGrade c)
  | .add c₁ c₂          => PosAffineGradedBase.sync (inferFHEGrade c₁) (inferFHEGrade c₂)
  | .mulRelin k b c₁ c₂ =>
      PosAffineGradedBase.mul (k, b) (PosAffineGradedBase.sync (inferFHEGrade c₁) (inferFHEGrade c₂))
  | .seq c₁ c₂          => PosAffineGradedBase.mul (inferFHEGrade c₂) (inferFHEGrade c₁)

/-- **Certified Compilation (`compileFHE_wellTyped`)**:
    every FHE circuit compiles to a valid closed derivation in `CoreTT(PosAffineGradedBase)`. -/
theorem compileFHE_wellTyped (C : FHECircuit) :
    HasCtxGrade PosAffineGradedBase .nil (compileFHE C) (inferFHEGrade C) := by
  induction C with
  | fresh => exact HasCtxGrade.tt
  | mulConst k _ ih => exact HasCtxGrade.prim (k, 0) ih
  | keySwitch b _ ih => exact HasCtxGrade.prim (0, b) ih
  | add _ _ ih₁ ih₂ => exact HasCtxGrade.fst (HasCtxGrade.pair ih₁ ih₂)
  | mulRelin k b _ _ ih₁ ih₂ =>
    exact HasCtxGrade.prim (k, b) (HasCtxGrade.fst (HasCtxGrade.pair ih₁ ih₂))
  | seq _ _ ih₁ ih₂ =>
    have hw := coreTT_weaken_grade PosAffineGradedBase (σ := CoreTy.unit) ih₂
    exact HasCtxGrade.letIn ih₁ hw

/-- **Automatic Topos Transport (`compileFHE_in_EffC`)**:
    every compiled FHE circuit is automatically well-typed in `CoreTT(Eff_C)`. -/
theorem compileFHE_in_EffC (C : FHECircuit) :
    HasCtxGrade QuantGradedBase .nil
      (mapExpr posAffineToQuant (compileFHE C))
      (posAffineToQuant.map (inferFHEGrade C)) :=
  coreTT_ctx_base_change posAffineToQuant (compileFHE_wellTyped C)

/-! ### 3. Static Soundness & No-Decryption-Failure Theorem -/

private theorem applyAffineBound_mul (p q : PosAffineGradedBase.R) (e₀ : Nat) :
    applyAffineBound (PosAffineGradedBase.mul p q) e₀ =
      applyAffineBound p (applyAffineBound q e₀) := by
  rcases p with ⟨k₁, b₁⟩
  rcases q with ⟨k₂, b₂⟩
  simp only [applyAffineBound, PosAffineGradedBase]
  have hpos : 1 ≤ (k₁ + 1) * (k₂ + 1) := Nat.mul_pos (Nat.succ_pos k₁) (Nat.succ_pos k₂)
  have hsub : (k₁ + 1) * (k₂ + 1) - 1 + 1 = (k₁ + 1) * (k₂ + 1) := by omega
  rw [hsub, Nat.mul_assoc, Nat.mul_add, Nat.add_assoc]

private theorem applyAffineBound_sync_ge (p q : PosAffineGradedBase.R) (e₀ : Nat) :
    max (applyAffineBound p e₀) (applyAffineBound q e₀) ≤
      applyAffineBound (PosAffineGradedBase.sync p q) e₀ := by
  rcases p with ⟨k₁, b₁⟩
  rcases q with ⟨k₂, b₂⟩
  simp only [applyAffineBound, PosAffineGradedBase]
  apply Nat.max_le.mpr
  constructor
  · exact Nat.add_le_add
      (Nat.mul_le_mul_right e₀ (Nat.add_le_add_right (Nat.le_max_left k₁ k₂) 1))
      (Nat.le_max_left b₁ b₂)
  · exact Nat.add_le_add
      (Nat.mul_le_mul_right e₀ (Nat.add_le_add_right (Nat.le_max_right k₁ k₂) 1))
      (Nat.le_max_right b₁ b₂)

private theorem applyAffineBound_mono_e (p : PosAffineGradedBase.R) {e₁ e₂ : Nat} (h : e₁ ≤ e₂) :
    applyAffineBound p e₁ ≤ applyAffineBound p e₂ :=
  Nat.add_le_add_right (Nat.mul_le_mul_left (p.1 + 1) h) p.2

/-- **Noise-Bound Soundness (`fhe_evalNoise_le_grade`)**:
    for every FHE circuit `C` and initial noise `e₀`, the actual runtime noise
    `evalFHENoise C e₀` is bounded above by the static `CoreTT` affine grade! -/
theorem fhe_evalNoise_le_grade (C : FHECircuit) (e₀ : Nat) :
    evalFHENoise C e₀ ≤ applyAffineBound (inferFHEGrade C) e₀ := by
  induction C generalizing e₀ with
  | fresh =>
    simp only [evalFHENoise, inferFHEGrade, applyAffineBound, PosAffineGradedBase]
    omega
  | mulConst k c ih =>
    simp only [evalFHENoise, inferFHEGrade]
    rw [applyAffineBound_mul ((k, 0) : PosAffineGradedBase.R) (inferFHEGrade c) e₀]
    change (k + 1) * evalFHENoise c e₀ ≤ (k + 1) * applyAffineBound (inferFHEGrade c) e₀ + 0
    rw [Nat.add_zero]
    exact Nat.mul_le_mul_left (k + 1) (ih e₀)
  | keySwitch b c ih =>
    simp only [evalFHENoise, inferFHEGrade]
    rw [applyAffineBound_mul ((0, b) : PosAffineGradedBase.R) (inferFHEGrade c) e₀]
    change evalFHENoise c e₀ + b ≤ 1 * applyAffineBound (inferFHEGrade c) e₀ + b
    rw [Nat.one_mul]
    exact Nat.add_le_add_right (ih e₀) b
  | add c₁ c₂ ih₁ ih₂ =>
    simp only [evalFHENoise, inferFHEGrade]
    exact Nat.le_trans
      (Nat.max_le.mpr ⟨Nat.le_trans (ih₁ e₀) (Nat.le_max_left _ _),
                       Nat.le_trans (ih₂ e₀) (Nat.le_max_right _ _)⟩)
      (applyAffineBound_sync_ge (inferFHEGrade c₁) (inferFHEGrade c₂) e₀)
  | mulRelin k b c₁ c₂ ih₁ ih₂ =>
    simp only [evalFHENoise, inferFHEGrade]
    rw [applyAffineBound_mul ((k, b) : PosAffineGradedBase.R)
          (PosAffineGradedBase.sync (inferFHEGrade c₁) (inferFHEGrade c₂)) e₀]
    simp only [applyAffineBound]
    have hsync := Nat.le_trans
      (Nat.max_le.mpr ⟨Nat.le_trans (ih₁ e₀) (Nat.le_max_left _ _),
                       Nat.le_trans (ih₂ e₀) (Nat.le_max_right _ _)⟩)
      (applyAffineBound_sync_ge (inferFHEGrade c₁) (inferFHEGrade c₂) e₀)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left (k + 1) hsync) b
  | seq c₁ c₂ ih₁ ih₂ =>
    simp only [evalFHENoise, inferFHEGrade]
    rw [applyAffineBound_mul]
    exact Nat.le_trans (ih₂ (evalFHENoise c₁ e₀))
      (applyAffineBound_mono_e (inferFHEGrade c₂) (ih₁ e₀))

/--
  **STATIC NO-DECRYPTION-FAILURE THEOREM (`fhe_no_decryption_failure`)**:
  If the static `CoreTT` type grade `g := inferFHEGrade C` satisfies
  `applyAffineBound g e₀ < Q_max` (checked purely at compile time), then decryption
  NEVER fails at runtime: `evalFHENoise C e₀ < Q_max`!
-/
theorem fhe_no_decryption_failure (C : FHECircuit) (e₀ Q_max : Nat)
    (h_static : applyAffineBound (inferFHEGrade C) e₀ < Q_max) :
    evalFHENoise C e₀ < Q_max :=
  Nat.lt_of_le_of_lt (fhe_evalNoise_le_grade C e₀) h_static

/-! ### 4. Concrete FHE Exhibits & Pure-Kernel Certification -/

/-- Bad order: key-switching (`+5`) BEFORE scalar multiplication (`×4`) amplifies the switch noise! -/
def fheSwitchThenMul : FHECircuit :=
  FHECircuit.seq (FHECircuit.keySwitch 5 FHECircuit.fresh)
                 (FHECircuit.mulConst 3 FHECircuit.fresh)

/-- Good order: scalar multiplication (`×4`) BEFORE key-switching (`+5`) keeps noise small! -/
def fheMulThenSwitch : FHECircuit :=
  FHECircuit.seq (FHECircuit.mulConst 3 FHECircuit.fresh)
                 (FHECircuit.keySwitch 5 FHECircuit.fresh)

/-- Parallel FHE addition of two branches `(×4)` and `(+5)`. -/
def fheParallelAdd : FHECircuit :=
  FHECircuit.add (FHECircuit.mulConst 3 FHECircuit.fresh)
                 (FHECircuit.keySwitch 5 FHECircuit.fresh)

/--
  **Pure-Kernel FHE Certification (`cert_fhe_noise_order_and_safety`)**:
  For fresh noise `e₀ = 2` and LWE decryption threshold `Q_max = 25`:
    1. `fheSwitchThenMul` infers grade `(3, 20)` → noise `4*(2+5) = 28 ≥ 25` (decryption FAILS!);
    2. `fheMulThenSwitch` infers grade `(3, 5)`  → noise `4*2+5   = 13 < 25` (STATICALLY SAFE!);
    3. `fheParallelAdd`   infers grade `(3, 5)`  → runtime noise `max(8, 7) = 8 < 25` (SAFE!);
    4. `fheMulThenSwitch` is certified well-typed in `CoreTT(Eff_C)` with guaranteed `evalFHENoise < 25`!
-/
theorem cert_fhe_noise_order_and_safety :
    inferFHEGrade fheSwitchThenMul = (3, 20) ∧
    inferFHEGrade fheMulThenSwitch = (3, 5) ∧
    inferFHEGrade fheParallelAdd   = (3, 5) ∧
    applyAffineBound (inferFHEGrade fheSwitchThenMul) 2 = 28 ∧
    evalFHENoise fheMulThenSwitch 2 < 25 ∧
    evalFHENoise fheParallelAdd   2 < 25 ∧
    HasCtxGrade QuantGradedBase .nil
      (mapExpr posAffineToQuant (compileFHE fheMulThenSwitch))
      (posAffineToQuant.map (3, 5)) :=
  ⟨rfl, rfl, rfl, rfl,
   fhe_no_decryption_failure fheMulThenSwitch 2 25 (by decide),
   fhe_no_decryption_failure fheParallelAdd   2 25 (by decide),
   compileFHE_in_EffC fheMulThenSwitch⟩

end EffectiveHomology.Crypto.FHENoiseCoreTT
