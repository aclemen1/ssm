/-
  EffectiveHomology.ExactCouple
  Couples exacts de Schoen (D, E, u, v, w) dans Ω^ℕ :
  - Construction formelle du sous-systeme image ImageSys(u) et preuve d'invariance de σ_D
  - Construction complete du couple exact derive (D', E', u', v', w')
  - Preuve formelle que le couple derive est un couple exact (les 3 exactitudes)
  - Iteration sur R pages (deriveN R) : D^(R) garde σ_D invariant,
    E^(R) admet exactement pageIter σ_E R (β^(R) = β_E invariant, α^(R) = β_E^[R] ∘ α_E) !
-/
import EffectiveHomology.ExactSequences

namespace EffectiveHomology

open Calculation

/-! ### 1. Sous-systeme image d'un morphisme f : A → B -/

/-- Groupe abelien im(f) ⊆ B pour un morphisme f : A → B. -/
def ImageGrp {A B : AbGrp} (f : AddHom A B) : AbGrp where
  carrier := { b : B.carrier // ∃ a : A.carrier, f.fn a = b }
  zero := ⟨B.zero, ⟨A.zero, f.map_zero⟩⟩
  add := fun x y =>
    ⟨B.add x.1 y.1, by
      rcases x.2 with ⟨a₁, ha₁⟩; rcases y.2 with ⟨a₂, ha₂⟩
      exact ⟨A.add a₁ a₂, by rw [f.map_add, ha₁, ha₂]⟩⟩
  neg := fun x =>
    ⟨B.neg x.1, by
      rcases x.2 with ⟨a, ha⟩
      exact ⟨A.neg a, by rw [f.map_neg, ha]⟩⟩
  add_assoc := fun a b c => Subtype.ext (B.add_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext (B.zero_add a.1)
  add_zero := fun a => Subtype.ext (B.add_zero a.1)
  add_neg := fun a => Subtype.ext (B.add_neg a.1)
  add_comm := fun a b => Subtype.ext (B.add_comm a.1 b.1)

/-- Systeme direct im(f) pour f : A → B dans Ω^ℕ. -/
def ImageSys {A B : DirectSystem} (f : SysHom A B) : DirectSystem where
  obj := fun i => ImageGrp (f.at_ i)
  step := fun i =>
    { fn := fun x =>
        ⟨(B.step i).fn x.1, by
          rcases x.2 with ⟨a, ha⟩
          exact ⟨(A.step i).fn a, by rw [f.comm, ha]⟩⟩
      map_zero := Subtype.ext (B.step i).map_zero
      map_add := fun a b => Subtype.ext ((B.step i).map_add a.1 b.1) }

theorem ImageSys_φTo_val {A B : DirectSystem} (f : SysHom A B)
    {j k : Nat} (h : j ≤ k) (x : ((ImageSys f).obj j).carrier) :
    (((ImageSys f).φTo j k h).fn x).1 = (B.φTo j k h).fn x.1 := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj
    have hr1 := (ImageSys f).φTo_refl 0 x
    have hr2 := B.φTo_refl 0 x.1
    rw [hr1, hr2]
  | succ m ih =>
    by_cases hjm : j ≤ m
    · have hs1 := (ImageSys f).φTo_succ hjm x
      have hs2 := B.φTo_succ hjm x.1
      rw [hs1, hs2]
      exact congrArg (B.step m).fn (ih hjm)
    · have hj : j = m + 1 := by omega
      subst hj
      have hr1 := (ImageSys f).φTo_refl (m + 1) x
      have hr2 := B.φTo_refl (m + 1) x.1
      rw [hr1, hr2]

/-- Calcul exact pour im(f) : cokerCalc σA σB = (max αA αB, βB). -/
theorem image_calc {A B : DirectSystem} (f : SysHom A B)
    {σA σB : Calculation} (hA : IsCalc A σA) (hB : IsCalc B σB) :
    IsCalc (ImageSys f) (cokerCalc σA σB) where
  epi_stab := by
    intro i j hj m x
    have hjA : σA.α i ≤ j := Nat.le_trans (Nat.le_max_left _ _) hj
    rcases x.2 with ⟨a_m, ham⟩
    obtain ⟨k, hjk, hmk, a_j, haj⟩ := hA.epi_stab i j hjA m a_m
    refine ⟨k, hjk, hmk, (⟨(f.at_ j).fn a_j, ⟨a_j, rfl⟩⟩ : ((ImageSys f).obj j).carrier), ?_⟩
    apply Subtype.ext
    have h1 := ImageSys_φTo_val f hjk (⟨(f.at_ j).fn a_j, ⟨a_j, rfl⟩⟩ : ((ImageSys f).obj j).carrier)
    have h2 := ImageSys_φTo_val f hmk x
    rw [h1, h2, ← f.comm_φTo hjk, haj, f.comm_φTo hmk, ham]
  ker_stab := by
    intro i j hj k hjk hk x ⟨m, hjm, hxm⟩
    have hjB : σB.α i ≤ j := Nat.le_trans (Nat.le_max_right _ _) hj
    apply Subtype.ext
    rw [ImageSys_φTo_val f hjk]
    apply hB.ker_stab i j hjB k hjk hk
    refine ⟨m, hjm, ?_⟩
    rw [← ImageSys_φTo_val f hjm, hxm]
    rfl

/-- Pour un endomorphisme u : D → D, im(u) conserve le MEME calcul σD ! -/
theorem endomorphism_image_calc {D : DirectSystem} (u : SysHom D D)
    {σD : Calculation} (hD : IsCalc D σD) :
    IsCalc (ImageSys u) σD := by
  have h := image_calc u hD hD
  have heq : cokerCalc σD σD = σD := by
    apply Calculation.ext
    · intro i; exact Nat.max_self (σD.α i)
    · intro j; rfl
  rw [heq] at h
  exact h

/-! ### 2. Couples exacts de Schoen et derivation -/

/-- Couple exact niveau par niveau (D, E, u : D → D, v : D → E, w : E → D) dans Ω^ℕ. -/
structure ExactCouple where
  D : DirectSystem
  E : DirectSystem
  u : SysHom D D
  v : SysHom D E
  w : SysHom E D
  ex_uv : ∀ i x, (v.at_ i).fn x = (E.obj i).zero ↔ ∃ y, (u.at_ i).fn y = x
  ex_vw : ∀ i x, (w.at_ i).fn x = (D.obj i).zero ↔ ∃ y, (v.at_ i).fn y = x
  ex_wu : ∀ i x, (u.at_ i).fn x = (D.obj i).zero ↔ ∃ y, (w.at_ i).fn y = x

namespace ExactCouple

/-- Differentielle d = v ∘ w : E → E du couple exact. -/
def diff (ec : ExactCouple) : SysHom ec.E ec.E where
  at_ := fun i => AddHom.comp (ec.v.at_ i) (ec.w.at_ i)
  comm := fun i x => by
    change (ec.v.at_ (i + 1)).fn ((ec.w.at_ (i + 1)).fn ((ec.E.step i).fn x)) =
           (ec.E.step i).fn ((ec.v.at_ i).fn ((ec.w.at_ i).fn x))
    rw [ec.w.comm, ec.v.comm]

theorem diff_sq_zero (ec : ExactCouple) (i : Nat) (x : (ec.E.obj i).carrier) :
    (ec.diff.at_ i).fn ((ec.diff.at_ i).fn x) = (ec.E.obj i).zero := by
  change (ec.v.at_ i).fn ((ec.w.at_ i).fn ((ec.v.at_ i).fn ((ec.w.at_ i).fn x))) = _
  have hwv : (ec.w.at_ i).fn ((ec.v.at_ i).fn ((ec.w.at_ i).fn x)) = (ec.D.obj i).zero :=
    (ec.ex_vw i _).mpr ⟨(ec.w.at_ i).fn x, rfl⟩
  rw [hwv, (ec.v.at_ i).map_zero]

/-- Complexe a la colimite (en fait niveau par niveau) associe a (E, d = v ∘ w). -/
def diffComplex (ec : ExactCouple) : ColimitComplex ec.E ec.E ec.E where
  d_prev := ec.diff
  d_curr := ec.diff
  dd_colim_zero := fun i x =>
    ⟨i, Nat.le_refl i, by rw [ec.diff_sq_zero, ec.E.φTo_map_zero]⟩

/-- v(x) est un cycle pour d = v ∘ w car w ∘ v = 0. -/
private theorem v_is_cycle (ec : ExactCouple) (i : Nat) (x : (ec.D.obj i).carrier) :
    (ec.diff.at_ i).fn ((ec.v.at_ i).fn x) = (ec.E.obj i).zero := by
  change (ec.v.at_ i).fn ((ec.w.at_ i).fn ((ec.v.at_ i).fn x)) = _
  have hwv : (ec.w.at_ i).fn ((ec.v.at_ i).fn x) = (ec.D.obj i).zero :=
    (ec.ex_vw i _).mpr ⟨x, rfl⟩
  rw [hwv, (ec.v.at_ i).map_zero]

/-- Independance du choix de l'antecedent dans u(x₁) = u(x₂) ⟹ [v(x₁)] = [v(x₂)] dans E'. -/
private theorem v'_well_defined (ec : ExactCouple) (i : Nat)
    {x₁ x₂ : (ec.D.obj i).carrier} (h : (ec.u.at_ i).fn x₁ = (ec.u.at_ i).fn x₂) :
    (Quotient.mk (homSetoid ec.diffComplex i) ⟨(ec.v.at_ i).fn x₁, ec.v_is_cycle i x₁⟩ :
      ((HbreveSys ec.diffComplex).obj i).carrier) =
    Quotient.mk (homSetoid ec.diffComplex i) ⟨(ec.v.at_ i).fn x₂, ec.v_is_cycle i x₂⟩ := by
  apply Quotient.sound
  have hsub : (ec.u.at_ i).fn ((ec.D.obj i).sub x₁ x₂) = (ec.D.obj i).zero := by
    rw [(ec.u.at_ i).map_sub, h, (ec.D.obj i).sub_self]
  obtain ⟨e, he⟩ := (ec.ex_wu i _).mp hsub
  refine ⟨e, ?_⟩
  change (ec.v.at_ i).fn ((ec.w.at_ i).fn e) = (ec.E.obj i).sub ((ec.v.at_ i).fn x₁) ((ec.v.at_ i).fn x₂)
  rw [he, (ec.v.at_ i).map_sub]

/-- Morphisme derive u' : D' → D' (restriction de u a im u). -/
def u' (ec : ExactCouple) : SysHom (ImageSys ec.u) (ImageSys ec.u) where
  at_ := fun i =>
    { fn := fun d => ⟨(ec.u.at_ i).fn d.1, ⟨d.1, rfl⟩⟩
      map_zero := Subtype.ext (ec.u.at_ i).map_zero
      map_add := fun a b => Subtype.ext ((ec.u.at_ i).map_add a.1 b.1) }
  comm := fun i d => Subtype.ext (ec.u.comm i d.1)

/-- Morphisme derive v' : D' → E' envoyant u(x) sur [v(x)]. -/
noncomputable def v' (ec : ExactCouple) : SysHom (ImageSys ec.u) (HbreveSys ec.diffComplex) where
  at_ := fun i =>
    { fn := fun d =>
        let x := Classical.choose d.2
        Quotient.mk (homSetoid ec.diffComplex i) ⟨(ec.v.at_ i).fn x, ec.v_is_cycle i x⟩
      map_zero := by
        have hspec : (ec.u.at_ i).fn (Classical.choose ((ImageSys ec.u).obj i).zero.2) =
                     (ec.u.at_ i).fn (ec.D.obj i).zero := by
          rw [Classical.choose_spec ((ImageSys ec.u).obj i).zero.2, (ec.u.at_ i).map_zero]
          rfl
        refine (ec.v'_well_defined i hspec).trans ?_
        apply congrArg (Quotient.mk _)
        exact Subtype.ext (ec.v.at_ i).map_zero
      map_add := fun a b => by
        let x := Classical.choose a.2
        let y := Classical.choose b.2
        let z := Classical.choose (((ImageSys ec.u).obj i).add a b).2
        have hspec : (ec.u.at_ i).fn z = (ec.u.at_ i).fn ((ec.D.obj i).add x y) := by
          rw [Classical.choose_spec (((ImageSys ec.u).obj i).add a b).2,
              (ec.u.at_ i).map_add, Classical.choose_spec a.2, Classical.choose_spec b.2]
          rfl
        refine (ec.v'_well_defined i hspec).trans ?_
        change Quotient.mk (homSetoid ec.diffComplex i) _ =
               Quotient.mk (homSetoid ec.diffComplex i) _
        apply congrArg (Quotient.mk _)
        exact Subtype.ext ((ec.v.at_ i).map_add x y) }
  comm := fun i d => by
    let x := Classical.choose d.2
    let x' := Classical.choose (((ImageSys ec.u).step i).fn d).2
    have hspec : (ec.u.at_ (i + 1)).fn x' = (ec.u.at_ (i + 1)).fn ((ec.D.step i).fn x) := by
      rw [Classical.choose_spec (((ImageSys ec.u).step i).fn d).2,
          ec.u.comm, Classical.choose_spec d.2]
      rfl
    refine (ec.v'_well_defined (i + 1) hspec).trans ?_
    change Quotient.mk (homSetoid ec.diffComplex (i + 1)) _ =
           Quotient.mk (homSetoid ec.diffComplex (i + 1)) _
    apply congrArg (Quotient.mk _)
    exact Subtype.ext (ec.v.comm i x)

/-- Formule directe de v' sur un element u(x) ∈ D'. -/
theorem v'_on_u (ec : ExactCouple) (i : Nat) (x : (ec.D.obj i).carrier) :
    (ec.v'.at_ i).fn ⟨(ec.u.at_ i).fn x, ⟨x, rfl⟩⟩ =
      Quotient.mk (homSetoid ec.diffComplex i) ⟨(ec.v.at_ i).fn x, ec.v_is_cycle i x⟩ := by
  exact ec.v'_well_defined i (Classical.choose_spec (⟨x, rfl⟩ : ∃ y, (ec.u.at_ i).fn y = (ec.u.at_ i).fn x))

/-- Morphisme derive w' : E' → D' envoyant [e] sur w(e) ∈ ker(v) = im(u). -/
def w' (ec : ExactCouple) : SysHom (HbreveSys ec.diffComplex) (ImageSys ec.u) where
  at_ := fun i =>
    { fn := Quotient.lift
        (fun z => ⟨(ec.w.at_ i).fn z.1, (ec.ex_uv i _).mp z.2⟩)
        (by
          intro z₁ z₂ ⟨e, he⟩
          apply Subtype.ext
          apply (ec.D.obj i).eq_of_sub_eq_zero
          rw [← (ec.w.at_ i).map_sub]
          have hsub : (ec.E.obj i).sub z₁.1 z₂.1 = (ec.v.at_ i).fn ((ec.w.at_ i).fn e) := he.symm
          rw [hsub]
          exact (ec.ex_vw i _).mpr ⟨(ec.w.at_ i).fn e, rfl⟩)
      map_zero := Subtype.ext (ec.w.at_ i).map_zero
      map_add := fun a b => by
        refine Quotient.inductionOn₂ a b fun x y => ?_
        exact Subtype.ext ((ec.w.at_ i).map_add x.1 y.1) }
  comm := fun i q => by
    refine Quotient.inductionOn q fun z => ?_
    exact Subtype.ext (ec.w.comm i z.1)

/-- Couple exact derive (D', E', u', v', w') avec preuve formelle des 3 exactitudes ! -/
noncomputable def derive (ec : ExactCouple) : ExactCouple where
  D := ImageSys ec.u
  E := HbreveSys ec.diffComplex
  u := ec.u'
  v := ec.v'
  w := ec.w'
  ex_uv := fun i d => by
    rcases d with ⟨b, ⟨x, rfl⟩⟩
    rw [ec.v'_on_u i x]
    constructor
    · intro hv0
      rcases Quotient.exact hv0 with ⟨e, he⟩
      have hvw : (ec.v.at_ i).fn ((ec.w.at_ i).fn e) = (ec.v.at_ i).fn x := by
        change (ec.diffComplex.d_prev.at_ i).fn e = (ec.v.at_ i).fn x
        simpa [AbGrp.sub_zero] using he
      have hvsub : (ec.v.at_ i).fn ((ec.D.obj i).sub x ((ec.w.at_ i).fn e)) = (ec.E.obj i).zero := by
        rw [(ec.v.at_ i).map_sub, hvw, (ec.E.obj i).sub_self]
      obtain ⟨z, hz⟩ := (ec.ex_uv i _).mp hvsub
      refine ⟨⟨(ec.u.at_ i).fn z, ⟨z, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change (ec.u.at_ i).fn ((ec.u.at_ i).fn z) = (ec.u.at_ i).fn x
      rw [hz, (ec.u.at_ i).map_sub]
      have huw : (ec.u.at_ i).fn ((ec.w.at_ i).fn e) = (ec.D.obj i).zero :=
        (ec.ex_wu i _).mpr ⟨e, rfl⟩
      rw [huw, (ec.D.obj i).sub_zero]
    · rintro ⟨⟨y, ⟨z, rfl⟩⟩, hy⟩
      have huy : (ec.u.at_ i).fn ((ec.u.at_ i).fn z) = (ec.u.at_ i).fn x := congrArg Subtype.val hy
      have hsub : (ec.u.at_ i).fn ((ec.D.obj i).sub x ((ec.u.at_ i).fn z)) = (ec.D.obj i).zero := by
        rw [(ec.u.at_ i).map_sub, huy, (ec.D.obj i).sub_self]
      obtain ⟨e, he⟩ := (ec.ex_wu i _).mp hsub
      apply Quotient.sound
      refine ⟨e, ?_⟩
      change (ec.v.at_ i).fn ((ec.w.at_ i).fn e) = (ec.E.obj i).sub ((ec.v.at_ i).fn x) (ec.E.obj i).zero
      rw [he, (ec.v.at_ i).map_sub, (ec.ex_uv i _).mpr ⟨z, rfl⟩]
  ex_vw := fun i q => by
    refine Quotient.inductionOn q fun z => ?_
    constructor
    · intro hw0
      have hwe : (ec.w.at_ i).fn z.1 = (ec.D.obj i).zero := congrArg Subtype.val hw0
      obtain ⟨x, hx⟩ := (ec.ex_vw i z.1).mp hwe
      refine ⟨⟨(ec.u.at_ i).fn x, ⟨x, rfl⟩⟩, ?_⟩
      rw [ec.v'_on_u i x]
      apply congrArg (Quotient.mk _)
      exact Subtype.ext hx
    · rintro ⟨⟨b, ⟨x, rfl⟩⟩, hvx⟩
      rw [ec.v'_on_u i x] at hvx
      rcases Quotient.exact hvx with ⟨e, he⟩
      apply Subtype.ext
      change (ec.w.at_ i).fn z.1 = (ec.D.obj i).zero
      have hwsub : (ec.w.at_ i).fn ((ec.E.obj i).sub ((ec.v.at_ i).fn x) z.1) = (ec.D.obj i).zero := by
        have h1 : (ec.E.obj i).sub ((ec.v.at_ i).fn x) z.1 = (ec.v.at_ i).fn ((ec.w.at_ i).fn e) := he.symm
        rw [h1]
        exact (ec.ex_vw i _).mpr ⟨(ec.w.at_ i).fn e, rfl⟩
      rw [(ec.w.at_ i).map_sub, (ec.ex_vw i _).mpr ⟨x, rfl⟩] at hwsub
      have heq : (ec.D.obj i).zero = (ec.w.at_ i).fn z.1 :=
        (ec.D.obj i).eq_of_sub_eq_zero hwsub
      exact heq.symm
  ex_wu := fun i d => by
    rcases d with ⟨b, ⟨x, rfl⟩⟩
    constructor
    · intro hu0
      have hub : (ec.u.at_ i).fn ((ec.u.at_ i).fn x) = (ec.D.obj i).zero := congrArg Subtype.val hu0
      obtain ⟨e, he⟩ := (ec.ex_wu i _).mp hub
      have hcyc : (ec.diff.at_ i).fn e = (ec.E.obj i).zero := by
        change (ec.v.at_ i).fn ((ec.w.at_ i).fn e) = _
        rw [he]
        exact (ec.ex_uv i _).mpr ⟨x, rfl⟩
      refine ⟨Quotient.mk (homSetoid ec.diffComplex i) ⟨e, hcyc⟩, ?_⟩
      exact Subtype.ext he
    · rintro ⟨q, hq⟩
      refine Quotient.inductionOn q (fun z hz => ?_) hq
      have hwe : (ec.w.at_ i).fn z.1 = (ec.u.at_ i).fn x := congrArg Subtype.val hz
      apply Subtype.ext
      change (ec.u.at_ i).fn ((ec.u.at_ i).fn x) = (ec.D.obj i).zero
      rw [← hwe]
      exact (ec.ex_wu i _).mpr ⟨z.1, rfl⟩

/-- Couple exact derive R fois : (D^(R), E^(R)). -/
noncomputable def deriveN (ec : ExactCouple) : Nat → ExactCouple
  | 0 => ec
  | r + 1 => (ec.deriveN r).derive

/--
  THEOREME DES COUPLES EXACTS DE SCHOEN (R pages) :
  Pour tout R ∈ ℕ :
    - D^(R) conserve le MEME calcul σ_D (strictement invariant !)
    - E^(R) admet exactement le calcul pageIter σ_E R
      (soit β^(R) = β_E invariant, et α^(R)(i) = β_E^[R](α_E(i))) !
-/
theorem deriveN_calc (ec : ExactCouple) {σD σE : Calculation}
    (hD : IsCalc ec.D σD) (hE : IsCalc ec.E σE) (R : Nat) :
    IsCalc (ec.deriveN R).D σD ∧ IsCalc (ec.deriveN R).E (Calculation.pageIter σE R) := by
  induction R with
  | zero => exact ⟨hD, hE⟩
  | succ r ih =>
    rcases ih with ⟨ihD, ihE⟩
    constructor
    · exact endomorphism_image_calc (ec.deriveN r).u ihD
    · exact effective_homology (ec.deriveN r).diffComplex ihE ihE ihE

end ExactCouple

end EffectiveHomology
