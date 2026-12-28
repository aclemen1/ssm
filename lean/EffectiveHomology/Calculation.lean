/-
  EffectiveHomology.Calculation
  Monoide non commutatif (C, ▷, ⊥) des calculs de stabilisation (α, β),
  synchronisation parallele ∨, bornes de filtrations (m etapes) et
  enveloppe monadique graduee (Calcul + Cout + Recherche).
-/

namespace EffectiveHomology

theorem max_le_max {a b c d : Nat} (h₁ : a ≤ b) (h₂ : c ≤ d) : max a c ≤ max b d := by
  omega

/-- Un calcul de stabilisation σ = (α, β) : deux fonctions monotones inflationnistes sur ℕ. -/
structure Calculation where
  α : Nat → Nat
  β : Nat → Nat
  α_infl : ∀ i, i ≤ α i
  α_mono : ∀ {i j}, i ≤ j → α i ≤ α j
  β_infl : ∀ j, j ≤ β j
  β_mono : ∀ {j k}, j ≤ k → β j ≤ β k

namespace Calculation

/-- Ordre partiel point a point sur les calculs. -/
instance : LE Calculation where
  le σ₁ σ₂ := (∀ i, σ₁.α i ≤ σ₂.α i) ∧ (∀ j, σ₁.β j ≤ σ₂.β j)

theorem le_refl (σ : Calculation) : σ ≤ σ :=
  ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩

theorem le_trans {σ₁ σ₂ σ₃ : Calculation} (h₁ : σ₁ ≤ σ₂) (h₂ : σ₂ ≤ σ₃) : σ₁ ≤ σ₃ :=
  ⟨fun i => Nat.le_trans (h₁.1 i) (h₂.1 i), fun j => Nat.le_trans (h₁.2 j) (h₂.2 j)⟩

/-- Element neutre ⊥ = (id, id). -/
def bot : Calculation where
  α := id
  β := id
  α_infl := fun _ => Nat.le_refl _
  α_mono := fun h => h
  β_infl := fun _ => Nat.le_refl _
  β_mono := fun h => h

theorem bot_le (σ : Calculation) : bot ≤ σ :=
  ⟨σ.α_infl, σ.β_infl⟩

/-- Synchronisation parallele (somme directe / Applicative) : σ₁ ∨ σ₂ = (max α₁ α₂, max β₁ β₂). -/
def sync (σ₁ σ₂ : Calculation) : Calculation where
  α := fun i => max (σ₁.α i) (σ₂.α i)
  β := fun j => max (σ₁.β j) (σ₂.β j)
  α_infl := fun i => Nat.le_trans (σ₁.α_infl i) (Nat.le_max_left _ _)
  α_mono := fun h => max_le_max (σ₁.α_mono h) (σ₂.α_mono h)
  β_infl := fun j => Nat.le_trans (σ₁.β_infl j) (Nat.le_max_left _ _)
  β_mono := fun h => max_le_max (σ₁.β_mono h) (σ₂.β_mono h)

/-- Composition sequentielle (extension 0 → A → B → C → 0) : σA ▷ σC = (max αA αC, βA ∘ βC). -/
def extComp (σA σC : Calculation) : Calculation where
  α := fun i => max (σA.α i) (σC.α i)
  β := fun j => σA.β (σC.β j)
  α_infl := fun i => Nat.le_trans (σA.α_infl i) (Nat.le_max_left _ _)
  α_mono := fun h => max_le_max (σA.α_mono h) (σC.α_mono h)
  β_infl := fun j => Nat.le_trans (σC.β_infl j) (σA.β_infl (σC.β j))
  β_mono := fun h => σA.β_mono (σC.β_mono h)

infixr:65 " ▷ " => extComp
infixl:60 " ⊔ᶜ " => sync

/-- Extensionalite sur Calculation. -/
theorem ext {σ₁ σ₂ : Calculation} (hα : ∀ i, σ₁.α i = σ₂.α i) (hβ : ∀ j, σ₁.β j = σ₂.β j) :
    σ₁ = σ₂ := by
  cases σ₁; cases σ₂
  simp only [Calculation.mk.injEq]
  exact ⟨funext hα, funext hβ⟩

/-- Associativite du monoide non commutatif (C, ▷, ⊥). -/
theorem extComp_assoc (σ₁ σ₂ σ₃ : Calculation) :
    (σ₁ ▷ σ₂) ▷ σ₃ = σ₁ ▷ (σ₂ ▷ σ₃) := by
  apply ext
  · intro i; exact Nat.max_assoc _ _ _
  · intro j; rfl

theorem bot_extComp (σ : Calculation) : bot ▷ σ = σ := by
  apply ext
  · intro i; exact Nat.max_eq_right (σ.α_infl i)
  · intro j; rfl

theorem extComp_bot (σ : Calculation) : σ ▷ bot = σ := by
  apply ext
  · intro i; exact Nat.max_eq_left (σ.α_infl i)
  · intro j; rfl

/-- Monotonie de ▷ en ses deux arguments. -/
theorem extComp_mono {σ₁ σ₁' σ₂ σ₂' : Calculation}
    (h₁ : σ₁ ≤ σ₁') (h₂ : σ₂ ≤ σ₂') : (σ₁ ▷ σ₂) ≤ (σ₁' ▷ σ₂') := by
  refine ⟨fun i => max_le_max (h₁.1 i) (h₂.1 i), fun j => ?_⟩
  exact Nat.le_trans (σ₁.β_mono (h₂.2 j)) (h₁.2 (σ₂'.β j))

/-- La composition sequentielle majore toujours la synchronisation parallele. -/
theorem sync_le_extComp (σ₁ σ₂ : Calculation) : (σ₁ ⊔ᶜ σ₂) ≤ (σ₁ ▷ σ₂) := by
  refine ⟨fun _ => Nat.le_refl _, fun j => ?_⟩
  apply Nat.max_le.mpr
  constructor
  · exact σ₁.β_mono (σ₂.β_infl j)
  · exact σ₁.β_infl (σ₂.β j)

/-- Formule exacte pour le conoyau C dans 0 → A → B → C → 0 (ou coker(f : A → B)). -/
def cokerCalc (σA σB : Calculation) : Calculation where
  α := fun i => max (σA.α i) (σB.α i)
  β := σB.β
  α_infl := fun i => Nat.le_trans (σA.α_infl i) (Nat.le_max_left _ _)
  α_mono := fun h => max_le_max (σA.α_mono h) (σB.α_mono h)
  β_infl := σB.β_infl
  β_mono := σB.β_mono

/-- Formule exacte pour le noyau A dans 0 → A → B → C → 0 (ou ker(f : B → C)). -/
def kerCalc (σB σC : Calculation) : Calculation where
  α := fun i => σC.β (max (σB.α i) (σC.α i))
  β := σB.β
  α_infl := fun i =>
    Nat.le_trans (Nat.le_trans (σB.α_infl i) (Nat.le_max_left _ _)) (σC.β_infl _)
  α_mono := fun h => σC.β_mono (max_le_max (σB.α_mono h) (σC.α_mono h))
  β_infl := σB.β_infl
  β_mono := σB.β_mono

/-- Formule exacte pour le terme median A₃ du Lemme des cinq niveau par niveau. -/
def fiveCalc (σ₁ σ₂ σ₄ σ₅ : Calculation) : Calculation :=
  (cokerCalc σ₁ σ₂) ▷ (kerCalc σ₄ σ₅)

/-- Formule exacte pour l'homologie effective H̆ₙ(C_*, d_*) (complexe a la colimite). -/
def homCalc (σ_prev σ_curr σ_next : Calculation) : Calculation where
  α := fun i => σ_next.β (max (σ_prev.α i) (max (σ_curr.α i) (σ_next.α i)))
  β := σ_curr.β
  α_infl := fun i =>
    Nat.le_trans
      (Nat.le_trans (σ_prev.α_infl i) (Nat.le_max_left _ _))
      (σ_next.β_infl _)
  α_mono := fun h =>
    σ_next.β_mono (max_le_max (σ_prev.α_mono h) (max_le_max (σ_curr.α_mono h) (σ_next.α_mono h)))
  β_infl := σ_curr.β_infl
  β_mono := σ_curr.β_mono

/-- Composition d'une liste de calculs pour une filtration de longueur m. -/
def foldExt : List Calculation → Calculation
  | [] => bot
  | σ :: rest => σ ▷ foldExt rest

/-- Calcul a delai additif constant : α(i) = i + a, β(j) = j + d. -/
def additive (a d : Nat) : Calculation where
  α := fun i => i + a
  β := fun j => j + d
  α_infl := fun i => Nat.le_add_right i a
  α_mono := fun h => Nat.add_le_add_right h a
  β_infl := fun j => Nat.le_add_right j d
  β_mono := fun h => Nat.add_le_add_right h d

/-- Borne lineaire exacte pour m extensions a delais additifs d₁, ..., dₘ. -/
theorem foldExt_additive_beta (ds : List (Nat × Nat)) (j : Nat) :
    (foldExt (ds.map fun p => additive p.1 p.2)).β j =
      j + (ds.map Prod.snd).foldr (· + ·) 0 := by
  induction ds with
  | nil => simp [foldExt, bot]
  | cons p rest ih =>
    change (foldExt (rest.map fun q => additive q.1 q.2)).β j + p.2 =
      j + (p.2 + (rest.map Prod.snd).foldr (· + ·) 0)
    rw [ih]
    omega

/-- Calcul a facteur multiplicatif : α(i) = max i a, β(j) = c * j (pour c ≥ 1). -/
def multiplicative (a c : Nat) (hc : 1 ≤ c) : Calculation where
  α := fun i => max i a
  β := fun j => c * j
  α_infl := fun i => Nat.le_max_left i a
  α_mono := fun h => max_le_max h (Nat.le_refl a)
  β_infl := fun j => by
    calc j = 1 * j := (Nat.one_mul j).symm
      _ ≤ c * j := Nat.mul_le_mul_right j hc
  β_mono := fun h => Nat.mul_le_mul_left c h

/-- Borne multiplicative (exponentielle en m) pour m extensions multiplicatives. -/
theorem foldExt_mult_beta (cs : List { c : Nat // 1 ≤ c }) (a j : Nat) :
    (foldExt (cs.map fun x => multiplicative a x.1 x.2)).β j =
      (cs.map Subtype.val).foldr (· * ·) 1 * j := by
  induction cs with
  | nil => simp [foldExt, bot]
  | cons x rest ih =>
    change x.1 * (foldExt (rest.map fun y => multiplicative a y.1 y.2)).β j =
      (x.1 * (rest.map Subtype.val).foldr (· * ·) 1) * j
    rw [ih, Nat.mul_assoc]

/-- Iteration sur R pages d'une suite spectrale (avec β invariant). -/
def pageIter (σ : Calculation) : Nat → Calculation
  | 0 => σ
  | r + 1 => homCalc (pageIter σ r) (pageIter σ r) (pageIter σ r)

/-- Sur R pages, β reste strictement invariant : β^(R) = β^(0). -/
theorem pageIter_beta (σ : Calculation) (R : Nat) :
    (pageIter σ R).β = σ.β := by
  induction R with
  | zero => rfl
  | succ r ih =>
    change (pageIter σ r).β = σ.β
    exact ih

/-- Sur R pages, α^(R)(i) = β^[R](α(i)) : exactement R iterations de β. -/
theorem pageIter_alpha (σ : Calculation) (R i : Nat) :
    (pageIter σ R).α i = Nat.repeat σ.β R (σ.α i) := by
  induction R with
  | zero => rfl
  | succ r ih =>
    change (pageIter σ r).β (max ((pageIter σ r).α i) (max ((pageIter σ r).α i) ((pageIter σ r).α i))) =
      σ.β (Nat.repeat σ.β r (σ.α i))
    rw [pageIter_beta, Nat.max_self, Nat.max_self, ih]

end Calculation

/-! ### Enveloppe monadique : (Calculation, ▷, ⊥) + Cout d'oracle -/

/-- Monoide de cout d'oracle (nombre d'appels SNF et d'operations elementaires). -/
structure OracleCost where
  snfCalls : Nat
  elemOps : Nat
  deriving DecidableEq, Repr

namespace OracleCost

def zero : OracleCost := ⟨0, 0⟩

def add (c₁ c₂ : OracleCost) : OracleCost :=
  ⟨c₁.snfCalls + c₂.snfCalls, c₁.elemOps + c₂.elemOps⟩

theorem add_assoc (c₁ c₂ c₃ : OracleCost) : add (add c₁ c₂) c₃ = add c₁ (add c₂ c₃) := by
  cases c₁; cases c₂; cases c₃
  simp [add, Nat.add_assoc]

theorem zero_add (c : OracleCost) : add zero c = c := by
  cases c; simp [add, zero]

theorem add_zero (c : OracleCost) : add c zero = c := by
  cases c; simp [add, zero]

end OracleCost

/--
  Monade d'enveloppe semantique EffM :
  porte une valeur, son calcul de stabilisation σ ∈ (C, ▷, ⊥) et son cout d'oracle.
  Le bind compose sequentiellement les calculs par ▷ (non commutatif, comme les extensions)
  et somme les couts d'oracle.
-/
structure EffM (α : Type u) where
  val : α
  calcBound : Calculation
  cost : OracleCost

namespace EffM

def pure (x : α) : EffM α := ⟨x, Calculation.bot, OracleCost.zero⟩

def bind (m : EffM α) (f : α → EffM β) : EffM β :=
  let r := f m.val
  ⟨r.val, r.calcBound ▷ m.calcBound, OracleCost.add m.cost r.cost⟩

instance : Monad EffM where
  pure := EffM.pure
  bind := EffM.bind

/-- Verification des 3 lois de monade pour EffM. -/
theorem left_id (x : α) (f : α → EffM β) :
    EffM.bind (EffM.pure x) f = f x := by
  cases h : f x with
  | mk v s c =>
    simp [EffM.bind, EffM.pure, h, Calculation.extComp_bot, OracleCost.zero_add]

theorem right_id (m : EffM α) :
    EffM.bind m EffM.pure = m := by
  cases m with
  | mk v s c =>
    simp [EffM.bind, EffM.pure, Calculation.bot_extComp, OracleCost.add_zero]

theorem assoc (m : EffM α) (f : α → EffM β) (g : β → EffM γ) :
    EffM.bind (EffM.bind m f) g = EffM.bind m (fun x => EffM.bind (f x) g) := by
  cases m with
  | mk v₁ s₁ c₁ =>
    cases hf : f v₁ with
    | mk v₂ s₂ c₂ =>
      cases hg : g v₂ with
      | mk v₃ s₃ c₃ =>
        simp [EffM.bind, hf, hg, Calculation.extComp_assoc, OracleCost.add_assoc]

end EffM

/--
  Couche de recherche (Algorithme 3.2 / exactitude a la colimite) :
  un calcul qui peut necessiter une recherche bornee par un budget (fuel) ou un module N_ex.
-/
def SearchM (α : Type u) := Nat → Option (EffM α)

namespace SearchM

def liftEff (m : EffM α) : SearchM α := fun _ => some m

def bind (m : SearchM α) (f : α → SearchM β) : SearchM β :=
  fun fuel =>
    match m fuel with
    | none => none
    | some e₁ =>
      match f e₁.val fuel with
      | none => none
      | some e₂ => some ⟨e₂.val, e₂.calcBound ▷ e₁.calcBound, OracleCost.add e₁.cost e₂.cost⟩

end SearchM

end EffectiveHomology
