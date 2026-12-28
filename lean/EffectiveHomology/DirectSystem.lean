/-
  EffectiveHomology.DirectSystem
  Groupes abeliens, morphismes, systemes directs A ∈ Ω^ℕ et
  predicat intrinseque IsCalc A σ (equivalent a im(φ_{j,k}) ≅ colim A dans AB5).
-/
import EffectiveHomology.Calculation

namespace EffectiveHomology

/-- Groupe abelien minimal (suffisant pour toute categorie abelienne AB5 via Freyd-Mitchell). -/
structure AbGrp where
  carrier : Type u
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a

namespace AbGrp

def sub (G : AbGrp) (a b : G.carrier) : G.carrier := G.add a (G.neg b)

theorem neg_add (G : AbGrp) (a : G.carrier) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

theorem sub_self (G : AbGrp) (a : G.carrier) : G.sub a a = G.zero := G.add_neg a

theorem eq_of_sub_eq_zero (G : AbGrp) {a b : G.carrier} (h : G.sub a b = G.zero) : a = b := by
  have h1 : G.add (G.sub a b) b = G.add G.zero b := congrArg (fun x => G.add x b) h
  unfold sub at h1
  rw [G.add_assoc, G.neg_add, G.add_zero, G.zero_add] at h1
  exact h1

theorem sub_eq_zero_of_eq (G : AbGrp) {a b : G.carrier} (h : a = b) : G.sub a b = G.zero := by
  rw [h]; exact G.sub_self b

theorem neg_zero (G : AbGrp) : G.neg G.zero = G.zero := by
  have h := G.add_neg G.zero
  rw [G.zero_add] at h
  exact h

theorem sub_zero (G : AbGrp) (a : G.carrier) : G.sub a G.zero = a := by
  unfold sub; rw [G.neg_zero, G.add_zero]

theorem neg_add_dist (G : AbGrp) (a b : G.carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have h0 : G.add (G.add a b) (G.add (G.neg a) (G.neg b)) = G.zero := by
    rw [G.add_assoc, G.add_comm b, G.add_assoc (G.neg a), G.neg_add, G.add_zero, G.add_neg]
  have h1 := congrArg (G.add (G.neg (G.add a b))) h0
  rw [← G.add_assoc, G.neg_add, G.zero_add, G.add_zero] at h1
  exact h1.symm

theorem sub_add_sub (G : AbGrp) (a₁ a₂ b₁ b₂ : G.carrier) :
    G.add (G.sub a₁ a₂) (G.sub b₁ b₂) = G.sub (G.add a₁ b₁) (G.add a₂ b₂) := by
  unfold sub
  rw [G.neg_add_dist, G.add_assoc, ← G.add_assoc (G.neg a₂), G.add_comm (G.neg a₂) b₁,
      G.add_assoc b₁, ← G.add_assoc a₁]

end AbGrp

/-- Morphisme de groupes abeliens. -/
structure AddHom (G H : AbGrp) where
  fn : G.carrier → H.carrier
  map_zero : fn G.zero = H.zero
  map_add : ∀ a b, fn (G.add a b) = H.add (fn a) (fn b)

namespace AddHom

theorem map_neg {G H : AbGrp} (f : AddHom G H) (a : G.carrier) :
    f.fn (G.neg a) = H.neg (f.fn a) := by
  have h1 : H.add (f.fn a) (f.fn (G.neg a)) = H.zero := by
    rw [← f.map_add, G.add_neg, f.map_zero]
  have h2 : H.add (H.neg (f.fn a)) (H.add (f.fn a) (f.fn (G.neg a))) =
            H.add (H.neg (f.fn a)) H.zero := congrArg (H.add (H.neg (f.fn a))) h1
  rw [← H.add_assoc, H.neg_add, H.zero_add, H.add_zero] at h2
  exact h2

theorem map_sub {G H : AbGrp} (f : AddHom G H) (a b : G.carrier) :
    f.fn (G.sub a b) = H.sub (f.fn a) (f.fn b) := by
  unfold AbGrp.sub
  rw [f.map_add, f.map_neg]

def idHom (G : AbGrp) : AddHom G G where
  fn := id
  map_zero := rfl
  map_add := fun _ _ => rfl

def comp {G H K : AbGrp} (g : AddHom H K) (f : AddHom G H) : AddHom G K where
  fn := fun x => g.fn (f.fn x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add := fun a b => by rw [f.map_add, g.map_add]

theorem inj_iff_ker_trivial {G H : AbGrp} (f : AddHom G H) :
    (∀ a b, f.fn a = f.fn b → a = b) ↔ (∀ a, f.fn a = H.zero → a = G.zero) := by
  constructor
  · intro hinj a ha
    apply hinj
    rw [ha, f.map_zero]
  · intro hker a b hab
    apply G.eq_of_sub_eq_zero
    apply hker
    rw [f.map_sub, hab, H.sub_self]

end AddHom

/-- Systeme direct (A_i, φ_i : A_i → A_{i+1})_{i ∈ ℕ}. -/
structure DirectSystem where
  obj : Nat → AbGrp
  step : ∀ i, AddHom (obj i) (obj (i + 1))

namespace DirectSystem

/-- Morphisme compose φ_{j,k} : A_j → A_k pour j ≤ k, par recurrence sur k. -/
def φTo (A : DirectSystem) (j : Nat) : ∀ k, j ≤ k → AddHom (A.obj j) (A.obj k)
  | 0, h =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    hj ▸ AddHom.idHom (A.obj 0)
  | k + 1, h =>
    if hjk : j ≤ k then
      AddHom.comp (A.step k) (A.φTo j k hjk)
    else
      have hjeq : j = k + 1 := by omega
      hjeq ▸ AddHom.idHom (A.obj (k + 1))

theorem φTo_refl (A : DirectSystem) (j : Nat) (x : (A.obj j).carrier) :
    (A.φTo j j (Nat.le_refl j)).fn x = x := by
  cases j with
  | zero => rfl
  | succ k =>
    unfold φTo
    have hnot : ¬ (k + 1 ≤ k) := by omega
    simp [hnot, AddHom.idHom]

theorem φTo_succ (A : DirectSystem) {j k : Nat} (h : j ≤ k) (x : (A.obj j).carrier) :
    (A.φTo j (k + 1) (Nat.le_succ_of_le h)).fn x =
      (A.step k).fn ((A.φTo j k h).fn x) := by
  conv => lhs; unfold φTo
  simp [h, AddHom.comp]

theorem φTo_trans (A : DirectSystem) {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k) (x : (A.obj i).carrier) :
    (A.φTo j k hjk).fn ((A.φTo i j hij).fn x) = (A.φTo i k (Nat.le_trans hij hjk)).fn x := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
    have hi : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans hij hjk)
    subst hi; subst hj
    simp [φTo_refl]
  | succ m ih =>
    by_cases hjm : j ≤ m
    · have him : i ≤ m := Nat.le_trans hij hjm
      rw [A.φTo_succ hjm, A.φTo_succ him, ih hjm]
    · have hj : j = m + 1 := by omega
      subst hj
      rw [A.φTo_refl]

theorem φTo_map_zero (A : DirectSystem) {j k : Nat} (h : j ≤ k) :
    (A.φTo j k h).fn (A.obj j).zero = (A.obj k).zero :=
  (A.φTo j k h).map_zero

theorem φTo_map_add (A : DirectSystem) {j k : Nat} (h : j ≤ k) (x y : (A.obj j).carrier) :
    (A.φTo j k h).fn ((A.obj j).add x y) =
      (A.obj k).add ((A.φTo j k h).fn x) ((A.φTo j k h).fn y) :=
  (A.φTo j k h).map_add x y

theorem φTo_map_sub (A : DirectSystem) {j k : Nat} (h : j ≤ k) (x y : (A.obj j).carrier) :
    (A.φTo j k h).fn ((A.obj j).sub x y) =
      (A.obj k).sub ((A.φTo j k h).fn x) ((A.φTo j k h).fn y) :=
  (A.φTo j k h).map_sub x y

end DirectSystem

/-- Morphisme de systemes directs f : A → B (commutant avec les transitions). -/
structure SysHom (A B : DirectSystem) where
  at_ : ∀ i, AddHom (A.obj i) (B.obj i)
  comm : ∀ i (x : (A.obj i).carrier),
    (at_ (i + 1)).fn ((A.step i).fn x) = (B.step i).fn ((at_ i).fn x)

namespace SysHom

theorem comm_φTo {A B : DirectSystem} (f : SysHom A B) {j k : Nat} (h : j ≤ k)
    (x : (A.obj j).carrier) :
    (f.at_ k).fn ((A.φTo j k h).fn x) = (B.φTo j k h).fn ((f.at_ j).fn x) := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj
    simp [DirectSystem.φTo_refl]
  | succ m ih =>
    by_cases hjm : j ≤ m
    · rw [A.φTo_succ hjm, B.φTo_succ hjm, f.comm, ih hjm]
    · have hj : j = m + 1 := by omega
      subst hj
      simp [DirectSystem.φTo_refl]

end SysHom

/--
  Predicat intrinseque : σ = (α, β) est un calcul valide pour le systeme direct A.
  - `epi_stab` : pour tout j ≥ α(i), ψ_j : A_j → colim A est surjectif
                 (tout x ∈ A_m se releve a un y ∈ A_j ayant meme image dans un A_k).
  - `ker_stab` : pour tout j ≥ α(i) et k ≥ β(j), ker(ψ_j) = ker(φ_{j,k})
                 (si x ∈ A_j s'annule dans un A_m, il s'annule deja dans A_k).
  Ensembles, ces deux conditions equivaut exactement a im(φ_{j,k}) ≅ colim A.
-/
structure IsCalc (A : DirectSystem) (σ : Calculation) : Prop where
  epi_stab :
    ∀ i j, σ.α i ≤ j → ∀ m (x : (A.obj m).carrier),
      ∃ (k : Nat) (hjk : j ≤ k) (hmk : m ≤ k) (y : (A.obj j).carrier),
        (A.φTo j k hjk).fn y = (A.φTo m k hmk).fn x
  ker_stab :
    ∀ i j, σ.α i ≤ j → ∀ k (hjk : j ≤ k), σ.β j ≤ k →
      ∀ (x : (A.obj j).carrier),
        (∃ (m : Nat) (hjm : j ≤ m), (A.φTo j m hjm).fn x = (A.obj m).zero) →
        (A.φTo j k hjk).fn x = (A.obj k).zero

/-- Affaiblissement : si σ₁ est un calcul valide pour A et σ₁ ≤ σ₂, alors σ₂ l'est aussi. -/
theorem IsCalc.weaken {A : DirectSystem} {σ₁ σ₂ : Calculation}
    (h : IsCalc A σ₁) (hle : σ₁ ≤ σ₂) : IsCalc A σ₂ where
  epi_stab := fun i j hj => h.epi_stab i j (Nat.le_trans (hle.1 i) hj)
  ker_stab := fun i j hj k hjk hk =>
    h.ker_stab i j (Nat.le_trans (hle.1 i) hj) k hjk (Nat.le_trans (hle.2 j) hk)

/-- Lemme auxiliaire : si x ∈ A_j et y ∈ A_j ont meme image dans un A_m, ils ont meme image dans A_k (k ≥ β j). -/
theorem IsCalc.eq_stab {A : DirectSystem} {σ : Calculation} (h : IsCalc A σ)
    {i j k : Nat} (hj : σ.α i ≤ j) (hjk : j ≤ k) (hk : σ.β j ≤ k)
    {x y : (A.obj j).carrier}
    (heq : ∃ (m : Nat) (hjm : j ≤ m), (A.φTo j m hjm).fn x = (A.φTo j m hjm).fn y) :
    (A.φTo j k hjk).fn x = (A.φTo j k hjk).fn y := by
  apply (A.obj k).eq_of_sub_eq_zero
  rw [← A.φTo_map_sub hjk]
  apply h.ker_stab i j hj k hjk hk
  rcases heq with ⟨m, hjm, hm⟩
  refine ⟨m, hjm, ?_⟩
  rw [A.φTo_map_sub hjm, hm, (A.obj m).sub_self]

end EffectiveHomology
