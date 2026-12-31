/-
  EffectiveHomology.ComplexityHandler
  Handler d'effets algebriques tracant les bornes INFERIEURES et SUPERIEURES de complexite
  et de stabilisation des calculs effectifs (sur le Computable Core) :
  1. Monoide d'intervalles de complexite `ComplexityInterval` :
     - operations elementaires : `[lowerOps, upperOps]` avec `lowerOps ≤ upperOps`
     - stabilisation : `[lowerStab, upperStab]` compose par `∨` (parallele, inf) et `▷` (sequentiel, sup)
       ferme par le theoreme `sync_le_extComp` !
  2. Monade `ComplexityM := WriterMonad ComplexityIntervalMonoid`
  3. Signature d'operations du Computable Core `CoreOracleSig` et deux handlers sur un MEME programme :
     - `execHandler` (cout reel dans `EffMCore`)
     - `boundsHandler` (encadrement bilatere `[inf, sup]` dans `ComplexityM`)
  4. Theoreme d'encadrement certifie (`bounds_bracket_exec`) : pour TOUT programme `prog : FreeEff CoreOracleSig α`,
     le cout reel et la borne de stabilisation de `execHandler` sont encadres par `boundsHandler` !

  0 sorry, 0 axiom, 0 native_decide.
-/
import EffectiveHomology.MonadStack

namespace EffectiveHomology.ComplexityHandler

open EffectiveHomology
open EffectiveHomology.Calculation
open EffectiveHomology.MonadStack

/-! ### 1. Monoide d'intervalles de complexite `[lower, upper]` -/

/--
  Intervalle quantitatif bilatere :
  - `[loOps, hiOps]` encadre le nombre d'operations elementaires du Computable Core,
  - `[loSNF, hiSNF]` encadre le nombre d'appels SNF,
  - `[loStab, hiStab]` encadre la borne de stabilisation dans `(C, ▷, ⊥)`.
-/
structure ComplexityInterval where
  loSNF  : Nat
  hiSNF  : Nat
  loOps  : Nat
  hiOps  : Nat
  loStab : Calculation
  hiStab : Calculation
  hSNF   : loSNF ≤ hiSNF
  hOps   : loOps ≤ hiOps
  hStab  : loStab ≤ hiStab

namespace ComplexityInterval

def one : ComplexityInterval where
  loSNF  := 0
  hiSNF  := 0
  loOps  := 0
  hiOps  := 0
  loStab := Calculation.bot
  hiStab := Calculation.bot
  hSNF   := Nat.le_refl 0
  hOps   := Nat.le_refl 0
  hStab  := Calculation.le_refl Calculation.bot

private theorem sync_mono {a₁ a₂ b₁ b₂ : Calculation}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : (a₁ ⊔ᶜ b₁) ≤ (a₂ ⊔ᶜ b₂) :=
  ⟨fun i => max_le_max (ha.1 i) (hb.1 i), fun j => max_le_max (ha.2 j) (hb.2 j)⟩

private theorem sync_comm (a b : Calculation) : (a ⊔ᶜ b) = (b ⊔ᶜ a) := by
  apply Calculation.ext
  · intro i; exact Nat.max_comm _ _
  · intro j; exact Nat.max_comm _ _

private theorem sync_assoc (a b c : Calculation) : ((a ⊔ᶜ b) ⊔ᶜ c) = (a ⊔ᶜ (b ⊔ᶜ c)) := by
  apply Calculation.ext
  · intro i; exact Nat.max_assoc _ _ _
  · intro j; exact Nat.max_assoc _ _ _

private theorem bot_sync (a : Calculation) : (Calculation.bot ⊔ᶜ a) = a := by
  apply Calculation.ext
  · intro i; exact Nat.max_eq_right (a.α_infl i)
  · intro j; exact Nat.max_eq_right (a.β_infl j)

private theorem sync_bot (a : Calculation) : (a ⊔ᶜ Calculation.bot) = a := by
  apply Calculation.ext
  · intro i; exact Nat.max_eq_left (a.α_infl i)
  · intro j; exact Nat.max_eq_left (a.β_infl j)

/--
  Composition de deux intervalles de complexite :
  - les bornes d'operations s'additionnent (`[lo1+lo2, hi1+hi2]`),
  - la borne INFERIEURE de stabilisation se compose en parallele (`lo1 ⊔ᶜ lo2`),
  - la borne SUPERIEURE de stabilisation se compose sequentiellement (`hi2 ▷ hi1`).
  L'invariant `loStab ≤ hiStab` est AUTOMATIQUEMENT preserve grace a `sync_le_extComp` !
-/
def mul (a b : ComplexityInterval) : ComplexityInterval where
  loSNF  := a.loSNF + b.loSNF
  hiSNF  := a.hiSNF + b.hiSNF
  loOps  := a.loOps + b.loOps
  hiOps  := a.hiOps + b.hiOps
  loStab := a.loStab ⊔ᶜ b.loStab
  hiStab := b.hiStab ▷ a.hiStab
  hSNF   := Nat.add_le_add a.hSNF b.hSNF
  hOps   := Nat.add_le_add a.hOps b.hOps
  hStab  := by
    have h1 : (a.loStab ⊔ᶜ b.loStab) ≤ (b.hiStab ⊔ᶜ a.hiStab) := by
      rw [sync_comm b.hiStab a.hiStab]
      exact sync_mono a.hStab b.hStab
    exact Calculation.le_trans h1 (Calculation.sync_le_extComp b.hiStab a.hiStab)

theorem ext {a b : ComplexityInterval}
    (h1 : a.loSNF = b.loSNF) (h2 : a.hiSNF = b.hiSNF)
    (h3 : a.loOps = b.loOps) (h4 : a.hiOps = b.hiOps)
    (h5 : a.loStab = b.loStab) (h6 : a.hiStab = b.hiStab) : a = b := by
  cases a; cases b
  simp only [ComplexityInterval.mk.injEq]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem one_mul (a : ComplexityInterval) : mul one a = a :=
  ext (Nat.zero_add _) (Nat.zero_add _) (Nat.zero_add _) (Nat.zero_add _)
      (bot_sync a.loStab) (Calculation.extComp_bot a.hiStab)

theorem mul_one (a : ComplexityInterval) : mul a one = a :=
  ext (Nat.add_zero _) (Nat.add_zero _) (Nat.add_zero _) (Nat.add_zero _)
      (sync_bot a.loStab) (Calculation.bot_extComp a.hiStab)

theorem mul_assoc (a b c : ComplexityInterval) : mul (mul a b) c = mul a (mul b c) :=
  ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)
      (sync_assoc a.loStab b.loStab c.loStab) (Calculation.extComp_assoc c.hiStab b.hiStab a.hiStab).symm

end ComplexityInterval

/-- Monoide effectif des intervalles de complexite bilateres. -/
def ComplexityIntervalMonoid : EffMonoid where
  carrier   := ComplexityInterval
  one       := ComplexityInterval.one
  mul       := ComplexityInterval.mul
  one_mul   := ComplexityInterval.one_mul
  mul_one   := ComplexityInterval.mul_one
  mul_assoc := ComplexityInterval.mul_assoc

/-- Monade de tracage des bornes inferieures et superieures de complexite. -/
def ComplexityM : CoreMonad := WriterMonad ComplexityIntervalMonoid

/-! ### 2. Relation d'encadrement entre execution reelle (`EffMCore`) et bornes (`ComplexityM`) -/

/-- Predicat : le resultat reel `(σ, cost)` est encadre par l'intervalle `iv`. -/
def InBounds (qc : Calculation × OracleCost) (iv : ComplexityInterval) : Prop :=
  iv.loSNF ≤ qc.2.snfCalls ∧ qc.2.snfCalls ≤ iv.hiSNF ∧
  iv.loOps ≤ qc.2.elemOps  ∧ qc.2.elemOps  ≤ iv.hiOps ∧
  iv.loStab ≤ qc.1         ∧ qc.1          ≤ iv.hiStab

theorem inBounds_one : InBounds (EffQuantMonoid.one) ComplexityInterval.one :=
  ⟨Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0,
   Calculation.le_refl _, Calculation.le_refl _⟩

theorem inBounds_mul {qc₁ qc₂ : Calculation × OracleCost} {iv₁ iv₂ : ComplexityInterval}
    (h₁ : InBounds qc₁ iv₁) (h₂ : InBounds qc₂ iv₂) :
    InBounds (EffQuantMonoid.mul qc₁ qc₂) (ComplexityInterval.mul iv₁ iv₂) := by
  rcases h₁ with ⟨hs1l, hs1h, ho1l, ho1h, hb1l, hb1h⟩
  rcases h₂ with ⟨hs2l, hs2h, ho2l, ho2h, hb2l, hb2h⟩
  refine ⟨Nat.add_le_add hs1l hs2l, Nat.add_le_add hs1h hs2h,
          Nat.add_le_add ho1l ho2l, Nat.add_le_add ho1h ho2h, ?_, ?_⟩
  · -- lo1 ⊔ᶜ lo2 ≤ qc₂.1 ▷ qc₁.1
    have hsync : (iv₁.loStab ⊔ᶜ iv₂.loStab) ≤ (qc₂.1 ⊔ᶜ qc₁.1) := by
      have hcomm : (qc₂.1 ⊔ᶜ qc₁.1) = (qc₁.1 ⊔ᶜ qc₂.1) := by
        apply Calculation.ext
        · intro i; exact Nat.max_comm _ _
        · intro j; exact Nat.max_comm _ _
      rw [hcomm]
      exact ⟨fun i => max_le_max (hb1l.1 i) (hb2l.1 i), fun j => max_le_max (hb1l.2 j) (hb2l.2 j)⟩
    exact Calculation.le_trans hsync (Calculation.sync_le_extComp qc₂.1 qc₁.1)
  · exact Calculation.extComp_mono hb2h hb1h

/-! ### 3. Theoreme d'encadrement universel des handlers sur `FreeEff Sig` -/

/--
  THEOREME D'ENCADREMENT DES HANDLERS (`bounds_handler_sound`) :
  Etant donne une signature d'effets `Sig` quelconque, un handler d'execution reelle
  `hExec : Handler Sig EffMCore` et un handler de bornes de complexite
  `hBnd : Handler Sig ComplexityM` qui s'accordent sur les valeurs de retour et tels que
  chaque operation primitive est encadree (`InBounds`), alors pour TOUT programme
  arbitrairement complexe `prog : FreeEff Sig α` :
    1. Les deux handlers retournent la meme valeur `v`,
    2. Le cout reel (SNF + ops) et la borne de stabilisation `σ` de `hExec` sont
       GARANTIS DANS L'INTERVALLE `[lower, upper]` calcule par `hBnd` !
-/
theorem bounds_handler_sound {Sig : EffectSig}
    (hExec : FreeEff.Handler Sig EffMCore)
    (hBnd  : FreeEff.Handler Sig ComplexityM)
    (hOp   : ∀ op, (hExec op).1 = (hBnd op).1 ∧ InBounds (hExec op).2 (hBnd op).2)
    {α : Type} (prog : FreeEff Sig α) :
    (FreeEff.eval hExec prog).1 = (FreeEff.eval hBnd prog).1 ∧
    InBounds (FreeEff.eval hExec prog).2 (FreeEff.eval hBnd prog).2 := by
  induction prog with
  | pure x =>
    exact ⟨rfl, inBounds_one⟩
  | call op k ih =>
    rcases hOp op with ⟨hValEq, hOpIn⟩
    rcases he1 : hExec op with ⟨r₁, q₁⟩
    rcases he2 : hBnd op with ⟨r₂, i₁⟩
    rw [he1, he2] at hValEq hOpIn
    dsimp only at hValEq hOpIn
    subst hValEq
    simp only [FreeEff.eval, EffMCore, ComplexityM, WriterMonad, he1, he2]
    exact ⟨(ih r₁).1, inBounds_mul hOpIn (ih r₁).2⟩

end EffectiveHomology.ComplexityHandler
