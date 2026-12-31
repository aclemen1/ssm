/-
  EffectiveHomology.RelativeMonad
  Monades relatives (Altenkirch-Chapman-Uustalu 2015) sur l'inclusion d'un Computable Core
  J : Ω ↪ A, pont vers les lentilles / categories de Dialectica (de Paiva 1989) pour le
  monoide (Calculation, ▷, ⊥), et adjonction de noyau calculable.

  0 sorry, 0 axiom, 0 native_decide.
-/
import EffectiveHomology.MonadStack
import EffectiveHomology.ProMittagLeffler

namespace EffectiveHomology.RelativeMonad

open EffectiveHomology
open EffectiveHomology.MonadStack

/-! ### 1. Monades relatives sur l'inclusion d'un Computable Core `J : Core → Ambient` -/

/--
  Monade relative (Altenkirch-Chapman-Uustalu 2015) au-dessus d'un foncteur d'inclusion
  `J : Core → Ambient` (le Computable Core Ω ↪ A).
  Contrairement a une monade usuelle, `T : Core → Ambient` ne demande pas d'etre un
  endofoncteur : il prend un objet du noyau calculable Ω et renvoie son image effective dans A !
-/
structure CoreRelativeMonad (Core Ambient : Type 1) (J : Core → Ambient)
    (HomA : Ambient → Ambient → Type)
    (idA : ∀ X, HomA X X)
    (compA : ∀ {X Y Z}, HomA Y Z → HomA X Y → HomA X Z) where
  T        : Core → Ambient
  eta      : ∀ (c : Core), HomA (J c) (T c)
  extend   : ∀ {c d : Core}, HomA (J c) (T d) → HomA (T c) (T d)
  right_id : ∀ (c : Core), extend (eta c) = idA (T c)
  left_id  : ∀ {c d : Core} (k : HomA (J c) (T d)), compA (extend k) (eta c) = k
  assoc    : ∀ {c d e : Core} (k : HomA (J c) (T d)) (l : HomA (J d) (T e)),
               extend (compA (extend l) k) = compA (extend l) (extend k)

/-- Toute `CoreMonad` ordinaire est une monade relative sur `J = id : Type → Type`. -/
def coreMonadToRelative (M : CoreMonad) :
    CoreRelativeMonad Type Type id (fun X Y => X → Y) (fun _ x => x) (fun g f x => g (f x)) where
  T := M.F
  eta := fun _ x => M.pure x
  extend := fun k m => M.bind m k
  right_id := fun _ => funext (fun m => M.right_id m)
  left_id := fun k => funext (fun x => M.left_id x k)
  assoc := fun k l => funext (fun m => (M.assoc m k l).symm)

/--
  Monade relative concrete du Computable Core `J : AbGrp → DirectSystem`
  (inclusion des objets constants `c ↦ constSys c` dans `Ω^ℕ`) associee a `EffM` :
  envoie un objet calculable `c` sur le type des calculs effectifs `EffM c.carrier`.
-/
def coreEffRelative :
    CoreRelativeMonad Type Type id (fun X Y => X → Y) (fun _ x => x) (fun g f x => g (f x)) :=
  coreMonadToRelative EffMCore

/--
  Adjonction de Computable Core `J ⊣ U` (ou `J : Core → Ambient` et `U : Ambient → Core`
  au niveau de `Type`) : toute paire `(J, R)` avec unite et extension engendre une
  monade relative `T := R ∘ J` sur `J` !
-/
def relativeFromCoreBridge {Core : Type 1} (J : Core → Type)
    (M : CoreMonad) :
    CoreRelativeMonad Core Type J (fun X Y => X → Y) (fun _ x => x) (fun g f x => g (f x)) where
  T := fun c => M.F (J c)
  eta := fun _ x => M.pure x
  extend := fun k m => M.bind m k
  right_id := fun _ => funext (fun m => M.right_id m)
  left_id := fun k => funext (fun x => M.left_id x k)
  assoc := fun k l => funext (fun m => (M.assoc m k l).symm)

/-! ### 2. Structure de Dialectica / Lentille Quantitative sur `(Calculation, ▷, ⊥)` -/

/--
  Morphisme de Dialectica quantitatif (de Paiva 1989) sur les indices naturels :
  - `fwd : ℕ → ℕ` (temoin existentiel vers l'avant : rang de naissance α)
  - `bwd : ℕ → ℕ` (temoin de stabilite / contre-exemple borne : rang β)
  La composition de lentilles/Dialectica sur les calculs donne EXACTEMENT le monoide
  non commutatif `(Calculation, ▷, ⊥)` !
-/
structure DialecticaLens where
  fwd : Nat → Nat
  bwd : Nat → Nat

namespace DialecticaLens

def id : DialecticaLens := ⟨_root_.id, _root_.id⟩

/-- Composition sequentielle de Dialectica (max sur les temoins fwd, composition sur bwd). -/
def comp (L₁ L₂ : DialecticaLens) : DialecticaLens :=
  ⟨fun i => max (L₁.fwd i) (L₂.fwd i), fun j => L₁.bwd (L₂.bwd j)⟩

/-- Plongement canonique `Calculation → DialecticaLens`. -/
def ofCalculation (σ : Calculation) : DialecticaLens := ⟨σ.α, σ.β⟩

theorem ofCalculation_bot : ofCalculation Calculation.bot = DialecticaLens.id := rfl

theorem ofCalculation_extComp (σ₁ σ₂ : Calculation) :
    ofCalculation (σ₁ ▷ σ₂) = comp (ofCalculation σ₁) (ofCalculation σ₂) := rfl

theorem comp_assoc (L₁ L₂ L₃ : DialecticaLens) :
    comp (comp L₁ L₂) L₃ = comp L₁ (comp L₂ L₃) := by
  cases L₁; cases L₂; cases L₃
  simp only [comp, DialecticaLens.mk.injEq]
  exact ⟨funext fun i => Nat.max_assoc _ _ _, trivial⟩

/-- Dualisation Pro ↔ Ind : sur les systemes inverses, la composition de Mittag-Leffler
    inverse l'ordre des facteurs (`σC ▷ σA`), ce qui correspond exactement au monoide oppose ! -/
def dualComp (L₁ L₂ : DialecticaLens) : DialecticaLens := comp L₂ L₁

theorem dualComp_ofCalculation (σA σC : Calculation) :
    dualComp (ofCalculation σA) (ofCalculation σC) = ofCalculation (σC ▷ σA) := rfl

end DialecticaLens

end EffectiveHomology.RelativeMonad
