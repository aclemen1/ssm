/-
  EffectiveHomology.MonadStack
  Socle categorique modulaire pour l'empilement des monades d'homologie effective :
  1. Monades formelles (`CoreMonad`), morphismes (`MonadHom`) et lois distributives de Beck (`DistributiveLaw`)
  2. Theoreme de composition de Beck (`BeckCompose`) + relevements canoniques (`BeckLiftL`, `BeckLiftR`)
  3. Monoides effectifs (`EffMonoid`), briques atomiques (`WriterMonad`, `ExceptMonad`, `ReaderMonad`)
     et leurs lois distributives generiques (dont la loi distributive tordue / produit semi-direct)
  4. Reconstruction automatique de `EffM`, `HInftyEffM` et `SearchObstructionM` comme piles de Beck
  5. Monades graduees sur `(Calculation, ▷, ⊥)` (`GradedEffM`) et monades indexees d'Atkey (`IndexedMonad`, `IxStateT`)
  6. Effets algebriques et handlers de Plotkin-Power (`FreeEff`, `Handler`, `interpret`, `handler_fusion`)
  7. Foncteurs adjoints effectifs (`CoreFunctor`, `CoreAdjunction`) et monade induite `R ∘ L`

  0 sorry, 0 axiom, 0 native_decide.
-/
import EffectiveHomology.Calculation
import EffectiveHomology.HInftyMonad

namespace EffectiveHomology.MonadStack

/-! ### 1. Monades formelles et morphismes de monades -/

/-- Une monade formelle sur `Type` munie de ses 3 lois. -/
structure CoreMonad where
  F        : Type → Type
  pure     : ∀ {α}, α → F α
  bind     : ∀ {α β}, F α → (α → F β) → F β
  left_id  : ∀ {α β} (x : α) (f : α → F β), bind (pure x) f = f x
  right_id : ∀ {α} (m : F α), bind m pure = m
  assoc    : ∀ {α β γ} (m : F α) (f : α → F β) (g : β → F γ),
               bind (bind m f) g = bind m (fun x => bind (f x) g)

namespace CoreMonad

def map (M : CoreMonad) {α β : Type} (f : α → β) (m : M.F α) : M.F β :=
  M.bind m (fun x => M.pure (f x))

def join (M : CoreMonad) {α : Type} (mm : M.F (M.F α)) : M.F α :=
  M.bind mm id

theorem map_id (M : CoreMonad) {α : Type} (m : M.F α) :
    M.map id m = m :=
  M.right_id m

theorem map_comp (M : CoreMonad) {α β γ : Type} (f : α → β) (g : β → γ) (m : M.F α) :
    M.map (fun x => g (f x)) m = M.map g (M.map f m) := by
  unfold map
  rw [M.assoc]
  congr 1
  funext x
  rw [M.left_id]

theorem map_pure (M : CoreMonad) {α β : Type} (f : α → β) (x : α) :
    M.map f (M.pure x) = M.pure (f x) :=
  M.left_id x (fun a => M.pure (f a))

theorem bind_eq_join_map (M : CoreMonad) {α β : Type} (m : M.F α) (f : α → M.F β) :
    M.bind m f = M.join (M.map f m) := by
  unfold join map
  rw [M.assoc]
  congr 1
  funext x
  rw [M.left_id]
  rfl

theorem join_pure (M : CoreMonad) {α : Type} (m : M.F α) :
    M.join (M.pure m) = m :=
  M.left_id m id

theorem join_map_pure (M : CoreMonad) {α : Type} (m : M.F α) :
    M.join (M.map M.pure m) = m := by
  unfold join map
  rw [M.assoc]
  have h : (fun (x : α) => M.bind (M.pure (M.pure x)) id) = M.pure := by
    funext x; exact M.left_id (M.pure x) id
  rw [h, M.right_id]

theorem join_map_join (M : CoreMonad) {α : Type} (mmm : M.F (M.F (M.F α))) :
    M.join (M.map M.join mmm) = M.join (M.join mmm) := by
  unfold join map
  rw [M.assoc, M.assoc]
  congr 1
  funext mm
  rw [M.left_id]
  rfl

theorem map_join (M : CoreMonad) {α β : Type} (f : α → β) (mm : M.F (M.F α)) :
    M.map f (M.join mm) = M.join (M.map (M.map f) mm) := by
  unfold join map
  rw [M.assoc, M.assoc]
  congr 1
  funext m
  rw [M.left_id]
  rfl

theorem bind_map (M : CoreMonad) {α β γ : Type} (f : α → β) (m : M.F α) (g : β → M.F γ) :
    M.bind (M.map f m) g = M.bind m (fun x => g (f x)) := by
  unfold map
  rw [M.assoc]
  congr 1
  funext x
  exact M.left_id (f x) g

theorem map_bind (M : CoreMonad) {α β γ : Type} (f : β → γ) (m : M.F α) (g : α → M.F β) :
    M.map f (M.bind m g) = M.bind m (fun x => M.map f (g x)) := by
  unfold map
  exact M.assoc m g (fun y => M.pure (f y))

end CoreMonad

/-- Morphisme de monades φ : M → N. -/
structure MonadHom (M N : CoreMonad) where
  run      : ∀ {α}, M.F α → N.F α
  map_pure : ∀ {α} (x : α), run (M.pure x) = N.pure x
  map_bind : ∀ {α β} (m : M.F α) (f : α → M.F β),
               run (M.bind m f) = N.bind (run m) (fun x => run (f x))

namespace MonadHom

def id (M : CoreMonad) : MonadHom M M where
  run := fun m => m
  map_pure := fun _ => rfl
  map_bind := fun _ _ => rfl

def comp {M N P : CoreMonad} (ψ : MonadHom N P) (φ : MonadHom M N) : MonadHom M P where
  run := fun m => ψ.run (φ.run m)
  map_pure := fun x => by rw [φ.map_pure, ψ.map_pure]
  map_bind := fun m f => by rw [φ.map_bind, ψ.map_bind]

theorem map_map {M N : CoreMonad} (φ : MonadHom M N) {α β : Type} (f : α → β) (m : M.F α) :
    φ.run (M.map f m) = N.map f (φ.run m) := by
  unfold CoreMonad.map
  rw [φ.map_bind]
  congr 1
  funext x
  exact φ.map_pure (f x)

end MonadHom

/-- Isomorphisme de monades M ≅ N. -/
structure MonadIso (M N : CoreMonad) where
  toHom     : MonadHom M N
  invHom    : MonadHom N M
  left_inv  : ∀ {α} (m : M.F α), invHom.run (toHom.run m) = m
  right_inv : ∀ {α} (n : N.F α), toHom.run (invHom.run n) = n

/-! ### 2. Lois distributives de Beck et composition automatique de monades -/

/--
  Loi distributive de Beck λ : T₂ ∘ T₁ ⇒ T₁ ∘ T₂ (Beck 1969).
  Permet de composer automatiquement deux monades T₁ et T₂ en une monade T₁ ∘ T₂
  sans jamais redemontrer les lois de monade ni les lois de relevement.
-/
structure DistributiveLaw (T₁ T₂ : CoreMonad) where
  dist         : ∀ {α}, T₂.F (T₁.F α) → T₁.F (T₂.F α)
  dist_natural : ∀ {α β} (f : α → β) (x : T₂.F (T₁.F α)),
                   dist (T₂.map (T₁.map f) x) = T₁.map (T₂.map f) (dist x)
  dist_pure₁   : ∀ {α} (x : T₂.F α),
                   dist (T₂.map T₁.pure x) = T₁.pure x
  dist_pure₂   : ∀ {α} (x : T₁.F α),
                   dist (T₂.pure x) = T₁.map T₂.pure x
  dist_join₁   : ∀ {α} (x : T₂.F (T₁.F (T₁.F α))),
                   dist (T₂.map T₁.join x) = T₁.join (T₁.map dist (dist x))
  dist_join₂   : ∀ {α} (x : T₂.F (T₂.F (T₁.F α))),
                   dist (T₂.join x) = T₁.map T₂.join (dist (T₂.map dist x))

namespace DistributiveLaw

/-- Multiplication μ_{T₁∘T₂} = T₁(μ₂) ∘ μ₁(T₂T₂) ∘ T₁(λ(T₂)). -/
def compJoin {T₁ T₂ : CoreMonad} (D : DistributiveLaw T₁ T₂) {α : Type}
    (mm : T₁.F (T₂.F (T₁.F (T₂.F α)))) : T₁.F (T₂.F α) :=
  T₁.map T₂.join (T₁.join (T₁.map D.dist mm))

/-- Bind de la monade composee T₁ ∘ T₂. -/
def compBind {T₁ T₂ : CoreMonad} (D : DistributiveLaw T₁ T₂) {α β : Type}
    (m : T₁.F (T₂.F α)) (f : α → T₁.F (T₂.F β)) : T₁.F (T₂.F β) :=
  D.compJoin (T₁.map (T₂.map f) m)

theorem compJoin_pure_outer {T₁ T₂ : CoreMonad} (D : DistributiveLaw T₁ T₂) {α : Type}
    (m : T₁.F (T₂.F α)) :
    D.compJoin (T₁.pure (T₂.pure m)) = m := by
  unfold compJoin
  rw [T₁.map_pure, T₁.join_pure, D.dist_pure₂, ← T₁.map_comp]
  have h : (fun (x : T₂.F α) => T₂.join (T₂.pure x)) = id := by
    funext x; exact T₂.join_pure x
  rw [h, T₁.map_id]

theorem compJoin_map_pure {T₁ T₂ : CoreMonad} (D : DistributiveLaw T₁ T₂) {α : Type}
    (m : T₁.F (T₂.F α)) :
    D.compJoin (T₁.map (T₂.map (fun (x : α) => T₁.pure (T₂.pure x))) m) = m := by
  unfold compJoin
  rw [← T₁.map_comp]
  have h1 : (fun (t : T₂.F α) => D.dist (T₂.map (fun (x : α) => T₁.pure (T₂.pure x)) t)) =
            (fun (t : T₂.F α) => T₁.pure (T₂.map T₂.pure t)) := by
    funext t
    rw [T₂.map_comp T₂.pure T₁.pure t, D.dist_pure₁]
  rw [h1, T₁.map_comp (T₂.map T₂.pure) T₁.pure m, T₁.join_map_pure, ← T₁.map_comp]
  have h2 : (fun (t : T₂.F α) => T₂.join (T₂.map T₂.pure t)) = id := by
    funext t; exact T₂.join_map_pure t
  rw [h2, T₁.map_id]

theorem compJoin_natural {T₁ T₂ : CoreMonad} (D : DistributiveLaw T₁ T₂) {α β : Type}
    (f : α → β) (mm : T₁.F (T₂.F (T₁.F (T₂.F α)))) :
    D.compJoin (T₁.map (T₂.map (T₁.map (T₂.map f))) mm) = T₁.map (T₂.map f) (D.compJoin mm) := by
  unfold compJoin
  rw [← T₁.map_comp]
  have h1 : (fun (x : T₂.F (T₁.F (T₂.F α))) => D.dist (T₂.map (T₁.map (T₂.map f)) x)) =
            (fun (x : T₂.F (T₁.F (T₂.F α))) => T₁.map (T₂.map (T₂.map f)) (D.dist x)) := by
    funext x; exact D.dist_natural (T₂.map f) x
  rw [h1, T₁.map_comp D.dist (T₁.map (T₂.map (T₂.map f))) mm,
      ← T₁.map_join (T₂.map (T₂.map f)), ← T₁.map_comp, ← T₁.map_comp]
  congr 1
  funext t
  exact (T₂.map_join f t).symm

/-- Associativite de la multiplication μ_{T₁∘T₂} (coeur du theoreme de Beck). -/
theorem compJoin_assoc {T₁ T₂ : CoreMonad} (D : DistributiveLaw T₁ T₂) {α : Type}
    (mmm : T₁.F (T₂.F (T₁.F (T₂.F (T₁.F (T₂.F α)))))) :
    D.compJoin (D.compJoin mmm) = D.compJoin (T₁.map (T₂.map D.compJoin) mmm) := by
  -- Forme canonique intermediaire :
  -- K := T₁.join (T₁.map (fun x => D.dist (T₂.map T₁.join (T₂.map (T₁.map D.dist) x))) mmm)
  have hlhs :
      D.compJoin (D.compJoin mmm) =
      T₁.map (fun (t : T₂.F (T₂.F (T₂.F α))) => T₂.join (T₂.join t))
        (T₁.join (T₁.map (fun x => D.dist (T₂.map T₁.join (T₂.map (T₁.map D.dist) x))) mmm)) := by
    unfold compJoin
    rw [← T₁.map_comp]
    have hdist2 :
        (fun (x : T₂.F (T₂.F (T₁.F (T₂.F α)))) => D.dist (T₂.join x)) =
        (fun (x : T₂.F (T₂.F (T₁.F (T₂.F α)))) => T₁.map T₂.join (D.dist (T₂.map D.dist x))) := by
      funext x; exact D.dist_join₂ x
    rw [hdist2]
    rw [T₁.map_comp (fun x => D.dist (T₂.map D.dist x)) (T₁.map T₂.join)]
    rw [← T₁.map_join T₂.join]
    rw [← T₁.map_comp]
    rw [T₁.map_join (fun x => D.dist (T₂.map D.dist x))]
    rw [← T₁.join_map_join]
    rw [← T₁.map_comp, ← T₁.map_comp]
    have hinner :
        (fun (x : T₂.F (T₁.F (T₂.F (T₁.F (T₂.F α))))) =>
          T₁.join (T₁.map (fun y => D.dist (T₂.map D.dist y)) (D.dist x))) =
        (fun (x : T₂.F (T₁.F (T₂.F (T₁.F (T₂.F α))))) =>
          D.dist (T₂.map T₁.join (T₂.map (T₁.map D.dist) x))) := by
      funext x
      rw [T₁.map_comp (T₂.map D.dist) D.dist (D.dist x)]
      rw [← D.dist_natural D.dist x]
      rw [← D.dist_join₁]
    rw [hinner]
  have hrhs :
      D.compJoin (T₁.map (T₂.map D.compJoin) mmm) =
      T₁.map (fun (t : T₂.F (T₂.F (T₂.F α))) => T₂.join (T₂.map T₂.join t))
        (T₁.join (T₁.map (fun x => D.dist (T₂.map T₁.join (T₂.map (T₁.map D.dist) x))) mmm)) := by
    unfold compJoin
    rw [← T₁.map_comp]
    have hstep :
        (fun (x : T₂.F (T₁.F (T₂.F (T₁.F (T₂.F α))))) =>
          D.dist (T₂.map (fun y => T₁.map T₂.join (T₁.join (T₁.map D.dist y))) x)) =
        (fun (x : T₂.F (T₁.F (T₂.F (T₁.F (T₂.F α))))) =>
          T₁.map (T₂.map T₂.join) (D.dist (T₂.map T₁.join (T₂.map (T₁.map D.dist) x)))) := by
      funext x
      rw [T₂.map_comp (fun y => T₁.join (T₁.map D.dist y)) (T₁.map T₂.join) x]
      rw [D.dist_natural T₂.join]
      rw [T₂.map_comp (T₁.map D.dist) T₁.join x]
    rw [hstep]
    rw [T₁.map_comp
          (fun x => D.dist (T₂.map T₁.join (T₂.map (T₁.map D.dist) x)))
          (T₁.map (T₂.map T₂.join)) mmm]
    rw [← T₁.map_join (T₂.map T₂.join)]
    rw [← T₁.map_comp]
  rw [hlhs, hrhs]
  congr 1
  funext t
  exact (T₂.join_map_join t).symm

end DistributiveLaw

/-- Theoreme de Beck (1969) : la composee `T₁ ∘ T₂` munie d'une loi distributive est une `CoreMonad`. -/
def BeckCompose {T₁ T₂ : CoreMonad} (D : DistributiveLaw T₁ T₂) : CoreMonad where
  F := fun α => T₁.F (T₂.F α)
  pure := fun x => T₁.pure (T₂.pure x)
  bind := D.compBind
  left_id := by
    intro α β x f
    unfold DistributiveLaw.compBind
    rw [T₁.map_pure, T₂.map_pure]
    exact D.compJoin_pure_outer (f x)
  right_id := by
    intro α m
    unfold DistributiveLaw.compBind
    exact D.compJoin_map_pure m
  assoc := by
    intro α β γ m f g
    unfold DistributiveLaw.compBind
    rw [← D.compJoin_natural g]
    rw [D.compJoin_assoc]
    rw [← T₁.map_comp]
    congr 1
    rw [← T₁.map_comp]
    congr 1
    funext x
    rw [← T₂.map_comp, ← T₂.map_comp]

/-- Relevement canonique gauche `BeckLiftL : T₁ → T₁ ∘ T₂`. -/
def BeckLiftL {T₁ T₂ : CoreMonad} (D : DistributiveLaw T₁ T₂) :
    MonadHom T₁ (BeckCompose D) where
  run := fun m => T₁.map T₂.pure m
  map_pure := fun x => T₁.map_pure T₂.pure x
  map_bind := by
    intro α β m f
    change T₁.map T₂.pure (T₁.bind m f) =
           D.compJoin (T₁.map (T₂.map (fun x => T₁.map T₂.pure (f x))) (T₁.map T₂.pure m))
    unfold DistributiveLaw.compJoin
    rw [← T₁.map_comp, ← T₁.map_comp]
    have h1 : (fun (x : α) => D.dist (T₂.map (fun y => T₁.map T₂.pure (f y)) (T₂.pure x))) =
              (fun (x : α) => T₁.map (T₂.map T₂.pure) (T₁.map T₂.pure (f x))) := by
      funext x
      rw [T₂.map_pure, D.dist_pure₂, ← T₁.map_comp, ← T₁.map_comp]
      congr 1; funext y; exact (T₂.map_pure T₂.pure y).symm
    rw [h1]
    rw [T₁.map_comp (fun x => T₁.map T₂.pure (f x)) (T₁.map (T₂.map T₂.pure)) m]
    rw [← T₁.map_join (T₂.map T₂.pure), ← T₁.map_comp]
    have h2 : (fun (t : T₂.F β) => T₂.join (T₂.map T₂.pure t)) = id := by
      funext t; exact T₂.join_map_pure t
    rw [h2, T₁.map_id, T₁.bind_eq_join_map, T₁.map_join, ← T₁.map_comp]

/-- Relevement canonique droit `BeckLiftR : T₂ → T₁ ∘ T₂`. -/
def BeckLiftR {T₁ T₂ : CoreMonad} (D : DistributiveLaw T₁ T₂) :
    MonadHom T₂ (BeckCompose D) where
  run := fun m => T₁.pure m
  map_pure := fun _ => rfl
  map_bind := by
    intro α β m f
    change T₁.pure (T₂.bind m f) =
           D.compJoin (T₁.map (T₂.map (fun x => T₁.pure (f x))) (T₁.pure m))
    unfold DistributiveLaw.compJoin
    rw [T₁.map_pure, T₁.map_pure, T₁.join_pure]
    rw [T₂.map_comp f T₁.pure m, D.dist_pure₁, T₁.map_pure, T₂.bind_eq_join_map]

/-! ### 3. Briques atomiques : Monoides, Writer, Except (Obstruction), Reader (Fuel) -/

/-- Monoide effectif (non necessairement commutatif, ex. `(Calculation^op, ▷, ⊥)`). -/
structure EffMonoid where
  carrier   : Type
  one       : carrier
  mul       : carrier → carrier → carrier
  one_mul   : ∀ x, mul one x = x
  mul_one   : ∀ x, mul x one = x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)

/-- Produit cartesien de deux monoides effectifs. -/
def ProdMonoid (M₁ M₂ : EffMonoid) : EffMonoid where
  carrier := M₁.carrier × M₂.carrier
  one := (M₁.one, M₂.one)
  mul := fun a b => (M₁.mul a.1 b.1, M₂.mul a.2 b.2)
  one_mul := fun ⟨x, y⟩ => by simp [M₁.one_mul, M₂.one_mul]
  mul_one := fun ⟨x, y⟩ => by simp [M₁.mul_one, M₂.mul_one]
  mul_assoc := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨x₃, y₃⟩ => by simp [M₁.mul_assoc, M₂.mul_assoc]

/-- Monoide libre des listes (traces de provenance / certificats). -/
def ListMonoid (α : Type) : EffMonoid where
  carrier := List α
  one := []
  mul := List.append
  one_mul := List.nil_append
  mul_one := List.append_nil
  mul_assoc := List.append_assoc

/-- Couche 1/2 : Monade Writer sur un monoide effectif quelconque W. -/
def WriterMonad (W : EffMonoid) : CoreMonad where
  F := fun α => α × W.carrier
  pure := fun x => (x, W.one)
  bind := fun ⟨x, w₁⟩ f => let ⟨y, w₂⟩ := f x; (y, W.mul w₁ w₂)
  left_id := by
    intro α β x f
    cases h : f x with
    | mk y w => simp [h, W.one_mul]
  right_id := by
    intro α ⟨x, w⟩
    simp [W.mul_one]
  assoc := by
    intro α β γ ⟨x, w₁⟩ f g
    cases hf : f x with
    | mk y w₂ =>
      cases hg : g y with
      | mk z w₃ => simp [hf, hg, W.mul_assoc]

/-- Couche 3a : Monade d'obstruction / erreur `Except E`. -/
def ExceptMonad (E : Type) : CoreMonad where
  F := fun α => Except E α
  pure := fun x => Except.ok x
  bind := fun m f => match m with | Except.error e => Except.error e | Except.ok x => f x
  left_id := fun _ _ => rfl
  right_id := fun m => by cases m <;> rfl
  assoc := fun m f g => by cases m <;> rfl

/-- Couche 3b : Monade d'environnement / budget de recherche `Reader R`. -/
def ReaderMonad (R : Type) : CoreMonad where
  F := fun α => R → α
  pure := fun x _ => x
  bind := fun m f r => f (m r) r
  left_id := fun _ _ => rfl
  right_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-! ### 4. Lois distributives generiques (composition libre des couches) -/

/--
  Loi distributive universelle `Writer W` a droite de n'importe quelle monade `T` :
  `λ : Writer W (T α) → T (Writer W α)`.
  Donne automatiquement `T ∘ Writer W` (ex. `EffM ∘ Trace`, `Reader ∘ EffM`, etc.).
-/
def writerRightDist (T : CoreMonad) (W : EffMonoid) :
    DistributiveLaw T (WriterMonad W) where
  dist := fun ⟨m, w⟩ => T.map (fun x => (x, w)) m
  dist_natural := by
    intro α β f ⟨m, w⟩
    dsimp [WriterMonad, CoreMonad.map]
    simp only [W.mul_one]
    rw [T.assoc, T.assoc]
    congr 1; funext x; rw [T.left_id, T.left_id]
  dist_pure₁ := by
    intro α ⟨x, w⟩
    dsimp [WriterMonad, CoreMonad.map]
    simp only [W.mul_one]
    exact T.map_pure (fun y => (y, w)) x
  dist_pure₂ := by
    intro α m
    rfl
  dist_join₁ := by
    intro α ⟨mm, w⟩
    dsimp [WriterMonad, CoreMonad.map]
    simp only [W.mul_one]
    change T.map (fun x => (x, w)) (T.join mm) =
           T.join (T.map (fun p => T.map (fun x => (x, p.2)) p.1) (T.map (fun m => (m, w)) mm))
    rw [← T.map_comp]
    exact T.map_join (fun x => (x, w)) mm
  dist_join₂ := by
    intro α ⟨⟨m, w₂⟩, w₁⟩
    dsimp [WriterMonad, CoreMonad.map, CoreMonad.join]
    simp only [W.mul_one]
    change T.map (fun x => (x, W.mul w₁ w₂)) m =
           T.map (fun p => (p.1.1, W.mul p.2 p.1.2))
             (T.map (fun p => (p, w₁)) (T.map (fun x => (x, w₂)) m))
    rw [← T.map_comp, ← T.map_comp]

/--
  Loi distributive `Except E` a droite de `Writer W` :
  `λ : Except E (Writer W α) → Writer W (Except E α)`.
  En cas d'obstruction (cocycle de Postnikov ou differentielle indeterminee),
  le resultat dans `Writer W (Except E α)` CONSERVE la borne de stabilisation et la trace !
-/
def writerExceptDist (W : EffMonoid) (E : Type) :
    DistributiveLaw (WriterMonad W) (ExceptMonad E) where
  dist := fun
    | Except.error e => (Except.error e, W.one)
    | Except.ok (x, w) => (Except.ok x, w)
  dist_natural := by
    intro α β f x
    cases x with
    | error e =>
      dsimp [WriterMonad, ExceptMonad, CoreMonad.map]
      simp [W.one_mul]
    | ok p =>
      rcases p with ⟨a, w⟩
      dsimp [WriterMonad, ExceptMonad, CoreMonad.map]
  dist_pure₁ := by
    intro α x
    cases x with
    | error e => rfl
    | ok a => rfl
  dist_pure₂ := by
    intro α ⟨a, w⟩
    dsimp [WriterMonad, ExceptMonad, CoreMonad.map]
    simp [W.mul_one]
  dist_join₁ := by
    intro α x
    cases x with
    | error e =>
      dsimp [WriterMonad, ExceptMonad, CoreMonad.map, CoreMonad.join]
      simp [W.one_mul]
    | ok p =>
      rcases p with ⟨⟨a, w₂⟩, w₁⟩
      dsimp [WriterMonad, ExceptMonad, CoreMonad.map, CoreMonad.join]
      simp [W.mul_one]
  dist_join₂ := by
    intro α x
    cases x with
    | error e =>
      dsimp [WriterMonad, ExceptMonad, CoreMonad.map, CoreMonad.join]
      simp [W.one_mul]
    | ok y =>
      cases y with
      | error e =>
        dsimp [WriterMonad, ExceptMonad, CoreMonad.map, CoreMonad.join]
        simp [W.one_mul]
      | ok p =>
        rcases p with ⟨a, w⟩
        dsimp [WriterMonad, ExceptMonad, CoreMonad.map, CoreMonad.join]
        simp [W.mul_one]

/--
  Loi distributive universelle `Reader R` a gauche de n'importe quelle monade `T` :
  `λ : T (R → α) → (R → T α)`.
  Permet d'envelopper n'importe quelle pile dans une couche de budget/environnement `Reader R`.
-/
def readerLeftDist (R : Type) (T : CoreMonad) :
    DistributiveLaw (ReaderMonad R) T where
  dist := fun m r => T.map (fun f => f r) m
  dist_natural := by
    intro α β f m
    funext r
    dsimp [ReaderMonad, CoreMonad.map]
    change T.map (fun g => g r) (T.map (fun h r' => f (h r')) m) =
           T.map f (T.map (fun h => h r) m)
    rw [← T.map_comp, ← T.map_comp]
  dist_pure₁ := by
    intro α m
    funext r
    dsimp [ReaderMonad, CoreMonad.map]
    change T.map (fun g => g r) (T.map (fun x _ => x) m) = m
    rw [← T.map_comp]
    exact T.map_id m
  dist_pure₂ := by
    intro α f
    funext r
    exact T.map_pure (fun g => g r) f
  dist_join₁ := by
    intro α m
    funext r
    dsimp [ReaderMonad, CoreMonad.map, CoreMonad.join]
    change T.map (fun g => g r) (T.map (fun h r' => h r' r') m) =
           T.map (fun g => g r) (T.map (fun h => h r) m)
    rw [← T.map_comp, ← T.map_comp]
  dist_join₂ := by
    intro α mm
    funext r
    dsimp [ReaderMonad, CoreMonad.map]
    change T.map (fun g => g r) (T.join mm) =
           T.join (T.map (fun h => h r) (T.map (fun m r' => T.map (fun g => g r') m) mm))
    rw [← T.map_comp]
    exact T.map_join (fun g => g r) mm

/-- Action par endomorphismes d'un monoide W₂ sur un monoide W₁ (pour loi distributive tordue). -/
structure MonoidAction (W₂ W₁ : EffMonoid) where
  act     : W₂.carrier → W₁.carrier → W₁.carrier
  act_one : ∀ w₁, act W₂.one w₁ = w₁
  act_mul : ∀ a b w₁, act (W₂.mul a b) w₁ = act a (act b w₁)
  map_one : ∀ a, act a W₁.one = W₁.one
  map_mul : ∀ a x y, act a (W₁.mul x y) = W₁.mul (act a x) (act a y)

/--
  Loi distributive TORDUE (produit semi-direct) entre deux monades Writer :
  `λ_act : Writer W₂ (Writer W₁ α) → Writer W₁ (Writer W₂ α)`
  donnee par `((x, w₁), w₂) ↦ ((x, w₂), act w₂ w₁)`.
  Capture les empilements non commutatifs ou une couche externe (ex. perturbation / page r)
  transforme le module de stabilisation de la couche interne !
-/
def semidirectWriterDist {W₁ W₂ : EffMonoid} (A : MonoidAction W₂ W₁) :
    DistributiveLaw (WriterMonad W₁) (WriterMonad W₂) where
  dist := fun ⟨⟨x, w₁⟩, w₂⟩ => ((x, w₂), A.act w₂ w₁)
  dist_natural := by
    intro α β f ⟨⟨x, w₁⟩, w₂⟩
    dsimp [WriterMonad, CoreMonad.map]
    simp [W₁.mul_one, W₂.mul_one]
  dist_pure₁ := by
    intro α ⟨x, w₂⟩
    dsimp [WriterMonad, CoreMonad.map]
    simp [W₂.mul_one, A.map_one]
  dist_pure₂ := by
    intro α ⟨x, w₁⟩
    dsimp [WriterMonad, CoreMonad.map]
    simp [A.act_one, W₁.mul_one]
  dist_join₁ := by
    intro α ⟨⟨⟨x, w₁'⟩, w₁⟩, w₂⟩
    dsimp [WriterMonad, CoreMonad.map, CoreMonad.join]
    simp [W₂.mul_one, W₁.mul_one, A.map_mul]
  dist_join₂ := by
    intro α ⟨⟨⟨x, w₁⟩, w₂'⟩, w₂⟩
    dsimp [WriterMonad, CoreMonad.map, CoreMonad.join]
    simp [W₁.mul_one, W₂.mul_one, A.act_mul]

/-! ### 5. Reconstruction automatique de `EffM`, `HInftyEffM` et `SearchObstructionM` -/

/-- Monoide oppose `(Calculation^op, ▷, ⊥)` tel que `mul σ₁ σ₂ = σ₂ ▷ σ₁`. -/
def CalcOpMonoid : EffMonoid where
  carrier := Calculation
  one := Calculation.bot
  mul := fun σ₁ σ₂ => σ₂ ▷ σ₁
  one_mul := fun σ => Calculation.extComp_bot σ
  mul_one := fun σ => Calculation.bot_extComp σ
  mul_assoc := fun σ₁ σ₂ σ₃ => (Calculation.extComp_assoc σ₃ σ₂ σ₁).symm

def OracleCostMonoid : EffMonoid where
  carrier := OracleCost
  one := OracleCost.zero
  mul := OracleCost.add
  one_mul := OracleCost.zero_add
  mul_one := OracleCost.add_zero
  mul_assoc := OracleCost.add_assoc

def HInftyCostMonoid : EffMonoid where
  carrier := HInftyCost
  one := ⟨0, 0⟩
  mul := HInftyCost.add
  one_mul := HInftyCost.zero_add
  mul_one := HInftyCost.add_zero
  mul_assoc := HInftyCost.add_assoc

/-- Monoide quantitatif d'effectivite `Q = Calculation^op × OracleCost`. -/
def EffQuantMonoid : EffMonoid := ProdMonoid CalcOpMonoid OracleCostMonoid

/-- `EffM` reconstruit comme `WriterMonad EffQuantMonoid` (0 preuve de loi de monade ad hoc). -/
def EffMCore : CoreMonad := WriterMonad EffQuantMonoid

/-- Enveloppe `CoreMonad` de notre `EffM` historique de `Calculation.lean`. -/
def LegacyEffM : CoreMonad where
  F := EffM
  pure := EffM.pure
  bind := EffM.bind
  left_id := EffM.left_id
  right_id := EffM.right_id
  assoc := EffM.assoc

/-- Isomorphisme exact de monades `EffMCore ≅ LegacyEffM`. -/
def effM_iso : MonadIso EffMCore LegacyEffM where
  toHom :=
    { run := fun ⟨x, σ, c⟩ => ⟨x, σ, c⟩
      map_pure := fun _ => rfl
      map_bind := fun ⟨x, σ₁, c₁⟩ f => by
        cases h : f x with
        | mk y p =>
          cases p with
          | mk σ₂ c₂ => rfl }
  invHom :=
    { run := fun m => (m.val, (m.calcBound, m.cost))
      map_pure := fun _ => rfl
      map_bind := fun m f => by
        cases m with
        | mk x σ₁ c₁ =>
          cases h : f x with
          | mk y σ₂ c₂ => rfl }
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

/-- Monoide de provenance H_infty = `List DiffProvenance × HInftyCost`. -/
def HInftyTraceMonoid : EffMonoid :=
  ProdMonoid (ListMonoid DiffProvenance) HInftyCostMonoid

/--
  `HInftyEffM` reconstruit AUTOMATIQUEMENT par composition de Beck :
  `EffMCore ∘ Writer HInftyTraceMonoid`.
-/
def HInftyMCore : CoreMonad :=
  BeckCompose (writerRightDist EffMCore HInftyTraceMonoid)

/-- Morphisme de relevement `EffMCore → HInftyMCore` obtenu GRATUITEMENT par Beck. -/
def liftEffToHInfty : MonadHom EffMCore HInftyMCore :=
  BeckLiftL (writerRightDist EffMCore HInftyTraceMonoid)

/--
  Pile modulaire `SearchObstructionM E` = `Reader Nat ∘ (EffMCore ∘ Except E)` :
  combine automatiquement budget de recherche, bornes de stabilisation `(C, ▷, ⊥)`,
  cout d'oracle, et capture d'obstructions explicites `E` (ex. cocycles de Postnikov)
  en conservant la borne de stabilisation meme en cas d'obstruction !
-/
def EffObstructionM (E : Type) : CoreMonad :=
  BeckCompose (writerExceptDist EffQuantMonoid E)

def SearchObstructionM (E : Type) : CoreMonad :=
  BeckCompose (readerLeftDist Nat (EffObstructionM E))

/-- Pile complete avec Trace de preuve `P` + Obstruction `E` + Quantitatif `Q` + Budget `Fuel`. -/
def FullStackM (P E : Type) : CoreMonad :=
  BeckCompose (readerLeftDist Nat
    (BeckCompose (writerRightDist (EffObstructionM E) (ListMonoid P))))

/-! ### 6. Monades graduees sur `(Calculation, ▷, ⊥)` (Katsumata) -/

/--
  Monade graduee `GradedEffM σ α` :
  la borne de stabilisation `σ ∈ (C, ▷, ⊥)` est portee dans le TYPE lui-meme !
  L'invariant `m.calcBound ≤ σ` etant dans `Prop`, les lois de monade graduee sont
  strictement exactes sans transport de type (`cast`).
-/
structure GradedEffM (σ : Calculation) (α : Type) where
  run   : EffM α
  bound : run.calcBound ≤ σ

namespace GradedEffM

def pure {α : Type} (x : α) : GradedEffM Calculation.bot α :=
  ⟨EffM.pure x, Calculation.le_refl Calculation.bot⟩

def bind {σ₁ σ₂ : Calculation} {α β : Type}
    (m : GradedEffM σ₁ α) (f : α → GradedEffM σ₂ β) :
    GradedEffM (σ₂ ▷ σ₁) β :=
  ⟨EffM.bind m.run (fun x => (f x).run),
   Calculation.extComp_mono (f m.run.val).bound m.bound⟩

/-- Affaiblissement monotone (subeffecting) : `σ₁ ≤ σ₂ → GradedEffM σ₁ α → GradedEffM σ₂ α`. -/
def weaken {σ₁ σ₂ : Calculation} {α : Type}
    (h : σ₁ ≤ σ₂) (m : GradedEffM σ₁ α) : GradedEffM σ₂ α :=
  ⟨m.run, Calculation.le_trans m.bound h⟩

theorem weaken_refl {σ : Calculation} {α : Type} (m : GradedEffM σ α) :
    weaken (Calculation.le_refl σ) m = m := by
  cases m; rfl

theorem weaken_comp {σ₁ σ₂ σ₃ : Calculation} {α : Type}
    (h₁ : σ₁ ≤ σ₂) (h₂ : σ₂ ≤ σ₃) (m : GradedEffM σ₁ α) :
    weaken h₂ (weaken h₁ m) = weaken (Calculation.le_trans h₁ h₂) m := by
  cases m; rfl

theorem left_id_run {σ : Calculation} {α β : Type} (x : α) (f : α → GradedEffM σ β) :
    (bind (pure x) f).run = (f x).run :=
  EffM.left_id x (fun a => (f a).run)

theorem right_id_run {σ : Calculation} {α : Type} (m : GradedEffM σ α) :
    (bind m pure).run = m.run :=
  EffM.right_id m.run

theorem assoc_run {σ₁ σ₂ σ₃ : Calculation} {α β γ : Type}
    (m : GradedEffM σ₁ α) (f : α → GradedEffM σ₂ β) (g : β → GradedEffM σ₃ γ) :
    (bind (bind m f) g).run = (bind m (fun x => bind (f x) g)).run :=
  EffM.assoc m.run (fun x => (f x).run) (fun y => (g y).run)

end GradedEffM

/-! ### 7. Monades indexees d'Atkey (`IndexedMonad`) et transformateur `IxStateT` -/

/--
  Monade indexee sur un type d'etats/pages `I` (Atkey 2009) :
  un calcul `F i j α` fait passer l'etat geometrique de l'indice `i` a l'indice `j`
  (ex. page `E_r → E_{r+1}` d'une suite spectrale, ou etage `P_{n-1} → P_n` d'une tour de Postnikov).
-/
structure IndexedMonad (I : Type) where
  F        : I → I → Type → Type
  pure     : ∀ {i α}, α → F i i α
  bind     : ∀ {i j k α β}, F i j α → (α → F j k β) → F i k β
  left_id  : ∀ {i j α β} (x : α) (f : α → F i j β), bind (pure x) f = f x
  right_id : ∀ {i j α} (m : F i j α), bind m pure = m
  assoc    : ∀ {i j k l α β γ} (m : F i j α) (f : α → F j k β) (g : β → F k l γ),
               bind (bind m f) g = bind m (fun x => bind (f x) g)

/--
  Transformateur d'etat indexe `IxStateT S M` au-dessus de N'IMPORTE QUELLE monade `M` :
  donne une monade indexee par `I` dont l'etat a l'indice `i` a pour type `S i`.
  Produit instantanement `SpecM r r'` (suites spectrales) et `PostM n m` (tours de Postnikov).
-/
def IxStateT {I : Type} (S : I → Type) (M : CoreMonad) : IndexedMonad I where
  F := fun i j α => S i → M.F (α × S j)
  pure := fun x s => M.pure (x, s)
  bind := fun m f s => M.bind (m s) (fun ⟨a, s'⟩ => f a s')
  left_id := by
    intro i j α β x f
    funext s
    exact M.left_id (x, s) (fun p => f p.1 p.2)
  right_id := by
    intro i j α m
    funext s
    have h : (fun p : α × S j => M.pure (p.1, p.2)) = M.pure := by
      funext ⟨a, sj⟩; rfl
    change M.bind (m s) (fun p => M.pure (p.1, p.2)) = m s
    rw [h, M.right_id]
  assoc := by
    intro i j k l α β γ m f g
    funext s
    exact M.assoc (m s) (fun p => f p.1 p.2) (fun q => g q.1 q.2)

/-- Relevement d'un calcul `M.F α` dans une transition stationnaire `IxStateT S M` (de `i` vers `i`). -/
def IxStateT.lift {I : Type} {S : I → Type} {M : CoreMonad} {i : I} {α : Type}
    (m : M.F α) : (IxStateT S M).F i i α :=
  fun s => M.map (fun a => (a, s)) m

theorem IxStateT.lift_pure {I : Type} {S : I → Type} {M : CoreMonad} {i : I} {α : Type} (x : α) :
    IxStateT.lift (S := S) (M := M) (i := i) (M.pure x) = (IxStateT S M).pure x := by
  funext s
  exact M.map_pure (fun a => (a, s)) x

theorem IxStateT.lift_bind {I : Type} {S : I → Type} {M : CoreMonad} {i : I} {α β : Type}
    (m : M.F α) (f : α → M.F β) :
    IxStateT.lift (S := S) (M := M) (i := i) (M.bind m f) =
    (IxStateT S M).bind (IxStateT.lift (S := S) (M := M) (i := i) m)
                        (fun x => IxStateT.lift (S := S) (M := M) (i := i) (f x)) := by
  funext s
  change M.map (fun b => (b, s)) (M.bind m f) =
         M.bind (M.map (fun a => (a, s)) m) (fun p => M.map (fun b => (b, p.2)) (f p.1))
  rw [M.map_bind, M.bind_map]

/-! ### 8. Effets algebriques et Handlers (Plotkin-Power) -/

/-- Signature d'operations d'oracle (syntaxe pure, independante de l'implementation). -/
structure EffectSig where
  Op   : Type
  Resp : Op → Type

/-- Monade libre engendree par une signature d'effets algebriques. -/
inductive FreeEff (Sig : EffectSig) (α : Type) where
  | pure : α → FreeEff Sig α
  | call : (op : Sig.Op) → (Sig.Resp op → FreeEff Sig α) → FreeEff Sig α

namespace FreeEff

def bind {Sig : EffectSig} {α β : Type} (m : FreeEff Sig α) (f : α → FreeEff Sig β) :
    FreeEff Sig β :=
  match m with
  | FreeEff.pure x => f x
  | FreeEff.call op k => FreeEff.call op (fun r => bind (k r) f)

theorem right_id {Sig : EffectSig} {α : Type} (m : FreeEff Sig α) :
    bind m FreeEff.pure = m := by
  induction m with
  | pure x => rfl
  | call op k ih =>
    change FreeEff.call op (fun r => bind (k r) FreeEff.pure) = FreeEff.call op k
    congr 1; funext r; exact ih r

theorem assoc {Sig : EffectSig} {α β γ : Type}
    (m : FreeEff Sig α) (f : α → FreeEff Sig β) (g : β → FreeEff Sig γ) :
    bind (bind m f) g = bind m (fun x => bind (f x) g) := by
  induction m with
  | pure x => rfl
  | call op k ih =>
    change FreeEff.call op (fun r => bind (bind (k r) f) g) =
           FreeEff.call op (fun r => bind (k r) (fun x => bind (f x) g))
    congr 1; funext r; exact ih r

/-- La monade libre `FreeEff Sig` est une `CoreMonad`. -/
def toCoreMonad (Sig : EffectSig) : CoreMonad where
  F := FreeEff Sig
  pure := FreeEff.pure
  bind := FreeEff.bind
  left_id := fun _ _ => rfl
  right_id := FreeEff.right_id
  assoc := FreeEff.assoc

/-- Un handler (interpreteur) de la signature `Sig` vers n'importe quelle monade cible `M`. -/
def Handler (Sig : EffectSig) (M : CoreMonad) : Type :=
  (op : Sig.Op) → M.F (Sig.Resp op)

/-- Evaluation d'un programme abstrait `FreeEff Sig α` par un handler `h`. -/
def eval {Sig : EffectSig} {M : CoreMonad} (h : Handler Sig M) {α : Type} :
    FreeEff Sig α → M.F α
  | FreeEff.pure x => M.pure x
  | FreeEff.call op k => M.bind (h op) (fun r => eval h (k r))

theorem eval_bind {Sig : EffectSig} {M : CoreMonad} (h : Handler Sig M)
    {α β : Type} (m : FreeEff Sig α) (f : α → FreeEff Sig β) :
    eval h (bind m f) = M.bind (eval h m) (fun x => eval h (f x)) := by
  induction m with
  | pure x =>
    change eval h (f x) = M.bind (M.pure x) (fun y => eval h (f y))
    exact (M.left_id x (fun y => eval h (f y))).symm
  | call op k ih =>
    change M.bind (h op) (fun r => eval h (bind (k r) f)) =
           M.bind (M.bind (h op) (fun r => eval h (k r))) (fun x => eval h (f x))
    rw [M.assoc]
    congr 1; funext r; exact ih r

/-- Theoreme fondamental des handlers : `eval h` est un morphisme de monades `FreeEff Sig → M`. -/
def interpret {Sig : EffectSig} {M : CoreMonad} (h : Handler Sig M) :
    MonadHom (toCoreMonad Sig) M where
  run := eval h
  map_pure := fun _ => rfl
  map_bind := eval_bind h

/--
  Theoreme de fusion des handlers :
  composer un interpreteur avec un morphisme de monades `φ : M → N` (ex. `BeckLiftL` ou projection d'oubli)
  equivaut a interpreter directement avec le handler transporte `φ ∘ h`.
-/
theorem handler_fusion {Sig : EffectSig} {M N : CoreMonad}
    (h : Handler Sig M) (φ : MonadHom M N) {α : Type} (prog : FreeEff Sig α) :
    φ.run (eval h prog) = eval (fun op => φ.run (h op)) prog := by
  induction prog with
  | pure x => exact φ.map_pure x
  | call op k ih =>
    change φ.run (M.bind (h op) (fun r => eval h (k r))) =
           N.bind (φ.run (h op)) (fun r => eval (fun o => φ.run (h o)) (k r))
    rw [φ.map_bind]
    congr 1; funext r; exact ih r

end FreeEff

/-! ### 9. Foncteurs adjoints effectifs (`CoreAdjunction`) et monade induite `R ∘ L` -/

/-- Endofoncteur formel sur `Type`. -/
structure CoreFunctor where
  F        : Type → Type
  map      : ∀ {α β}, (α → β) → F α → F β
  map_id   : ∀ {α} (x : F α), map id x = x
  map_comp : ∀ {α β γ} (f : α → β) (g : β → γ) (x : F α),
               map (fun a => g (f a)) x = map g (map f x)

/--
  Adjonction formelle `L ⊣ R` donnee par son unite `η : Id ⇒ R ∘ L`,
  sa co-unite `ε : L ∘ R ⇒ Id`, leurs naturalites et les 2 identites triangulaires.
  Modele les adjonctions topologiques (`G ⊣ W-bar`, `Σ ⊣ Ω`, Dold-Kan)
  qui engendrent les monades de resolutions bar/cobar et de Bousfield-Kan.
-/
structure CoreAdjunction (L R : CoreFunctor) where
  unit        : ∀ {α}, α → R.F (L.F α)
  counit      : ∀ {α}, L.F (R.F α) → α
  unit_nat    : ∀ {α β} (f : α → β) (x : α),
                  R.map (L.map f) (unit x) = unit (f x)
  counit_nat  : ∀ {α β} (f : α → β) (x : L.F (R.F α)),
                  f (counit x) = counit (L.map (R.map f) x)
  tri_left    : ∀ {α} (x : L.F α), counit (L.map unit x) = x
  tri_right   : ∀ {α} (x : R.F α), R.map counit (unit x) = x

/-- Toute adjonction `L ⊣ R` engendre canoniquement une `CoreMonad` `R ∘ L`. -/
def CoreAdjunction.toMonad {L R : CoreFunctor} (A : CoreAdjunction L R) : CoreMonad where
  F := fun α => R.F (L.F α)
  pure := A.unit
  bind := fun m f => R.map A.counit (R.map (L.map f) m)
  left_id := by
    intro α β x f
    rw [A.unit_nat, A.tri_right]
  right_id := by
    intro α m
    rw [← R.map_comp]
    have h : (fun (y : L.F α) => A.counit (L.map A.unit y)) = id := by
      funext y; exact A.tri_left y
    rw [h, R.map_id]
  assoc := by
    intro α β γ m f g
    rw [← R.map_comp, ← R.map_comp, ← R.map_comp, ← R.map_comp]
    congr 1
    funext y
    change A.counit (L.map g (A.counit (L.map f y))) =
           A.counit (L.map (fun x => R.map A.counit (R.map (L.map g) (f x))) y)
    rw [A.counit_nat (L.map g) (L.map f y)]
    rw [A.counit_nat A.counit (L.map (R.map (L.map g)) (L.map f y))]
    rw [← L.map_comp, ← L.map_comp]

end EffectiveHomology.MonadStack
