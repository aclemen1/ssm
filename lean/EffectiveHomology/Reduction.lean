/-
  EffectiveHomology.Reduction
  Reductions d'oracles (retractations fortes de Rubio-Sergeraert) et
  Lemme de Perturbation Fondamental (Basic Perturbation Lemma, Brown 1967)
  dans le cadre monadique E_Ω :
  1. Transfert de IsCalc par retractation et isomorphisme de systemes directs
  2. Reduction de complexes a la colimite : IsCalc (HbreveSys C_hat) σ ↔ IsCalc (HbreveSys C) σ
  3. Algebre des endomorphismes sur AbGrp et serie geometrique tronquee
  4. Lemme de Perturbation Fondamental (bpl_reduction) : preuve complete
     (d_hat'² = 0, morphismes de chaines f', g', f'∘g' = id, homotopie, conditions annexes)
-/
import EffectiveHomology.ExactSequences

namespace EffectiveHomology

open Calculation

/-! ### 1. Transfert de IsCalc par retractation et isomorphisme dans Ω^ℕ -/

/--
  Si A est retracte de B dans Ω^ℕ (r ∘ s = id_A), tout calcul valide pour B
  est directement un calcul valide pour A (sans aucune perte de borne !).
-/
theorem retract_calc {A B : DirectSystem}
    (r : SysHom B A) (s : SysHom A B)
    (hrs : ∀ i (x : (A.obj i).carrier), (r.at_ i).fn ((s.at_ i).fn x) = x)
    {σ : Calculation} (hB : IsCalc B σ) :
    IsCalc A σ where
  epi_stab := by
    intro i j hj m x
    obtain ⟨k, hjk, hmk, b_j, hb⟩ := hB.epi_stab i j hj m ((s.at_ m).fn x)
    refine ⟨k, hjk, hmk, (r.at_ j).fn b_j, ?_⟩
    rw [← r.comm_φTo hjk, hb, r.comm_φTo hmk, hrs m x]
  ker_stab := by
    intro i j hj k hjk hk x ⟨m, hjm, hxm⟩
    have hbs : (B.φTo j k hjk).fn ((s.at_ j).fn x) = (B.obj k).zero := by
      apply hB.ker_stab i j hj k hjk hk
      refine ⟨m, hjm, ?_⟩
      rw [← s.comm_φTo hjm, hxm, (s.at_ m).map_zero]
    have h1 := congrArg (r.at_ k).fn hbs
    rw [r.comm_φTo hjk, hrs j x, (r.at_ k).map_zero] at h1
    exact h1

/-- Transfert bidirectionnel de IsCalc par isomorphisme de systemes directs. -/
theorem sysIso_calc {A B : DirectSystem}
    (f : SysHom A B) (g : SysHom B A)
    (hfg : ∀ i (y : (B.obj i).carrier), (f.at_ i).fn ((g.at_ i).fn y) = y)
    (hgf : ∀ i (x : (A.obj i).carrier), (g.at_ i).fn ((f.at_ i).fn x) = x)
    {σ : Calculation} :
    IsCalc B σ ↔ IsCalc A σ :=
  ⟨retract_calc g f hgf, retract_calc f g hfg⟩

/-! ### 2. Reduction de complexes a la colimite et transfert d'homologie effective -/

/--
  Reduction de chaines (au sens de Rubio-Sergeraert) autour du degre n
  entre un grand complexe cc = (C_{n+1} → C_n → C_{n-1}) et un petit complexe
  cc_hat = (Ĉ_{n+1} → Ĉ_n → Ĉ_{n-1}) dans Ω^ℕ.
  Note : les homotopies h_curr, h_next n'ont meme pas besoin de commuter avec les
  transitions du systeme direct pour induire un isomorphisme en homologie effective.
-/
structure ChainReduction
    {C_prev C_curr C_next Ch_prev Ch_curr Ch_next : DirectSystem}
    (cc : ColimitComplex C_prev C_curr C_next)
    (cc_hat : ColimitComplex Ch_prev Ch_curr Ch_next) where
  f_prev : SysHom C_prev Ch_prev
  f_curr : SysHom C_curr Ch_curr
  f_next : SysHom C_next Ch_next
  g_prev : SysHom Ch_prev C_prev
  g_curr : SysHom Ch_curr C_curr
  g_next : SysHom Ch_next C_next
  f_comm_prev : ∀ i (u : (C_prev.obj i).carrier),
    (cc_hat.d_prev.at_ i).fn ((f_prev.at_ i).fn u) = (f_curr.at_ i).fn ((cc.d_prev.at_ i).fn u)
  f_comm_curr : ∀ i (x : (C_curr.obj i).carrier),
    (cc_hat.d_curr.at_ i).fn ((f_curr.at_ i).fn x) = (f_next.at_ i).fn ((cc.d_curr.at_ i).fn x)
  g_comm_prev : ∀ i (u : (Ch_prev.obj i).carrier),
    (cc.d_prev.at_ i).fn ((g_prev.at_ i).fn u) = (g_curr.at_ i).fn ((cc_hat.d_prev.at_ i).fn u)
  g_comm_curr : ∀ i (x : (Ch_curr.obj i).carrier),
    (cc.d_curr.at_ i).fn ((g_curr.at_ i).fn x) = (g_next.at_ i).fn ((cc_hat.d_curr.at_ i).fn x)
  h_curr : ∀ i, AddHom (C_curr.obj i) (C_prev.obj i)
  h_next : ∀ i, AddHom (C_next.obj i) (C_curr.obj i)
  fg_curr : ∀ i (y : (Ch_curr.obj i).carrier),
    (f_curr.at_ i).fn ((g_curr.at_ i).fn y) = y
  gf_htpy : ∀ i (x : (C_curr.obj i).carrier),
    (C_curr.obj i).sub x ((g_curr.at_ i).fn ((f_curr.at_ i).fn x)) =
      (C_curr.obj i).add
        ((cc.d_prev.at_ i).fn ((h_curr i).fn x))
        ((h_next i).fn ((cc.d_curr.at_ i).fn x))

namespace ChainReduction

/-- Morphisme induit f_* : H̆ₙ(C) → H̆ₙ(Ĉ). -/
def inducedF
    {C_prev C_curr C_next Ch_prev Ch_curr Ch_next : DirectSystem}
    {cc : ColimitComplex C_prev C_curr C_next}
    {cc_hat : ColimitComplex Ch_prev Ch_curr Ch_next}
    (red : ChainReduction cc cc_hat) :
    SysHom (HbreveSys cc) (HbreveSys cc_hat) where
  at_ := fun i =>
    { fn := Quotient.lift
        (fun z => Quotient.mk (homSetoid cc_hat i)
          ⟨(red.f_curr.at_ i).fn z.1, by
            rw [red.f_comm_curr i z.1, z.2, (red.f_next.at_ i).map_zero]⟩)
        (by
          intro z₁ z₂ ⟨u, hu⟩
          apply Quotient.sound
          refine ⟨(red.f_prev.at_ i).fn u, ?_⟩
          rw [red.f_comm_prev i u, hu, (red.f_curr.at_ i).map_sub])
      map_zero := by
        apply congrArg (Quotient.mk _)
        exact Subtype.ext (red.f_curr.at_ i).map_zero
      map_add := fun a b => by
        refine Quotient.inductionOn₂ a b fun x y => ?_
        apply congrArg (Quotient.mk _)
        exact Subtype.ext ((red.f_curr.at_ i).map_add x.1 y.1) }
  comm := fun i q => by
    refine Quotient.inductionOn q fun z => ?_
    apply congrArg (Quotient.mk _)
    exact Subtype.ext (red.f_curr.comm i z.1)

/-- Morphisme induit g_* : H̆ₙ(Ĉ) → H̆ₙ(C). -/
def inducedG
    {C_prev C_curr C_next Ch_prev Ch_curr Ch_next : DirectSystem}
    {cc : ColimitComplex C_prev C_curr C_next}
    {cc_hat : ColimitComplex Ch_prev Ch_curr Ch_next}
    (red : ChainReduction cc cc_hat) :
    SysHom (HbreveSys cc_hat) (HbreveSys cc) where
  at_ := fun i =>
    { fn := Quotient.lift
        (fun z => Quotient.mk (homSetoid cc i)
          ⟨(red.g_curr.at_ i).fn z.1, by
            rw [red.g_comm_curr i z.1, z.2, (red.g_next.at_ i).map_zero]⟩)
        (by
          intro z₁ z₂ ⟨u, hu⟩
          apply Quotient.sound
          refine ⟨(red.g_prev.at_ i).fn u, ?_⟩
          rw [red.g_comm_prev i u, hu, (red.g_curr.at_ i).map_sub])
      map_zero := by
        apply congrArg (Quotient.mk _)
        exact Subtype.ext (red.g_curr.at_ i).map_zero
      map_add := fun a b => by
        refine Quotient.inductionOn₂ a b fun x y => ?_
        apply congrArg (Quotient.mk _)
        exact Subtype.ext ((red.g_curr.at_ i).map_add x.1 y.1) }
  comm := fun i q => by
    refine Quotient.inductionOn q fun z => ?_
    apply congrArg (Quotient.mk _)
    exact Subtype.ext (red.g_curr.comm i z.1)

theorem induced_fg
    {C_prev C_curr C_next Ch_prev Ch_curr Ch_next : DirectSystem}
    {cc : ColimitComplex C_prev C_curr C_next}
    {cc_hat : ColimitComplex Ch_prev Ch_curr Ch_next}
    (red : ChainReduction cc cc_hat) (i : Nat)
    (q : ((HbreveSys cc_hat).obj i).carrier) :
    (red.inducedF.at_ i).fn ((red.inducedG.at_ i).fn q) = q := by
  refine Quotient.inductionOn q fun z => ?_
  apply congrArg (Quotient.mk _)
  exact Subtype.ext (red.fg_curr i z.1)

theorem induced_gf
    {C_prev C_curr C_next Ch_prev Ch_curr Ch_next : DirectSystem}
    {cc : ColimitComplex C_prev C_curr C_next}
    {cc_hat : ColimitComplex Ch_prev Ch_curr Ch_next}
    (red : ChainReduction cc cc_hat) (i : Nat)
    (q : ((HbreveSys cc).obj i).carrier) :
    (red.inducedG.at_ i).fn ((red.inducedF.at_ i).fn q) = q := by
  refine Quotient.inductionOn q fun z => ?_
  symm
  apply Quotient.sound
  refine ⟨(red.h_curr i).fn z.1, ?_⟩
  have hhtpy := red.gf_htpy i z.1
  rw [z.2, (red.h_next i).map_zero, (C_curr.obj i).add_zero] at hhtpy
  exact hhtpy.symm

end ChainReduction

/--
  TRANSFERT D'ORACLE PAR REDUCTION DE CHAINES :
  Une reduction (f, g, h) : C_* ⇒ Ĉ_* induit un isomorphisme de systemes directs
  H̆ₙ(C) ≅ H̆ₙ(Ĉ), et transfere donc exactement tout calcul σ sans aucune perte de borne !
-/
theorem reduction_transfers_calc
    {C_prev C_curr C_next Ch_prev Ch_curr Ch_next : DirectSystem}
    {cc : ColimitComplex C_prev C_curr C_next}
    {cc_hat : ColimitComplex Ch_prev Ch_curr Ch_next}
    (red : ChainReduction cc cc_hat) {σ : Calculation} :
    IsCalc (HbreveSys cc_hat) σ ↔ IsCalc (HbreveSys cc) σ :=
  sysIso_calc red.inducedF red.inducedG red.induced_fg red.induced_gf

/--
  HOMOLOGIE EFFECTIVE VIA REDUCTION :
  Meme si le grand complexe C_* n'est pas dans E_Ω (ou a des bornes enormes),
  il suffit que le petit complexe Ĉ_* soit dans E_Ω pour obtenir un calcul
  de H̆ₙ(C_*) avec borne homCalc σ̂_{n+1} σ̂_n σ̂_{n-1} (β invariant).
-/
theorem reduction_effective_homology
    {C_prev C_curr C_next Ch_prev Ch_curr Ch_next : DirectSystem}
    {cc : ColimitComplex C_prev C_curr C_next}
    {cc_hat : ColimitComplex Ch_prev Ch_curr Ch_next}
    (red : ChainReduction cc cc_hat)
    {σ_prev σ_curr σ_next : Calculation}
    (h_prev : IsCalc Ch_prev σ_prev)
    (h_curr : IsCalc Ch_curr σ_curr)
    (h_next : IsCalc Ch_next σ_next) :
    IsCalc (HbreveSys cc) (homCalc σ_prev σ_curr σ_next) :=
  (reduction_transfers_calc red).mp (effective_homology cc_hat h_prev h_curr h_next)

/-! ### 3. Algebre des morphismes de groupes abeliens et serie geometrique tronquee -/

theorem AbGrp.neg_neg (G : AbGrp) (a : G.carrier) : G.neg (G.neg a) = a := by
  have hz := G.add_neg (G.neg a)
  have hz2 := G.neg_add a
  have h3 := congrArg (G.add (G.neg (G.neg a))) hz2
  rw [← G.add_assoc, G.add_comm (G.neg (G.neg a)), hz, G.zero_add, G.add_zero] at h3
  exact h3.symm

namespace AddHom

theorem ext {G H : AbGrp} {f g : AddHom G H} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

def zeroHom (G H : AbGrp) : AddHom G H where
  fn := fun _ => H.zero
  map_zero := rfl
  map_add := fun _ _ => (H.zero_add H.zero).symm

def addHom {G H : AbGrp} (f g : AddHom G H) : AddHom G H where
  fn := fun x => H.add (f.fn x) (g.fn x)
  map_zero := by rw [f.map_zero, g.map_zero, H.zero_add]
  map_add := fun a b => by
    rw [f.map_add, g.map_add, H.add_assoc, ← H.add_assoc (f.fn b),
        H.add_comm (f.fn b) (g.fn a), H.add_assoc (g.fn a), ← H.add_assoc (f.fn a)]

def negHom {G H : AbGrp} (f : AddHom G H) : AddHom G H where
  fn := fun x => H.neg (f.fn x)
  map_zero := by rw [f.map_zero, H.neg_zero]
  map_add := fun a b => by rw [f.map_add, H.neg_add_dist]

def subHom {G H : AbGrp} (f g : AddHom G H) : AddHom G H :=
  addHom f (negHom g)

theorem add_assoc_hom {G H : AbGrp} (a b c : AddHom G H) :
    addHom (addHom a b) c = addHom a (addHom b c) :=
  ext fun _ => H.add_assoc _ _ _

theorem add_comm_hom {G H : AbGrp} (a b : AddHom G H) :
    addHom a b = addHom b a :=
  ext fun _ => H.add_comm _ _

theorem zero_add_hom {G H : AbGrp} (a : AddHom G H) :
    addHom (zeroHom G H) a = a :=
  ext fun _ => H.zero_add _

theorem add_zero_hom {G H : AbGrp} (a : AddHom G H) :
    addHom a (zeroHom G H) = a :=
  ext fun _ => H.add_zero _

theorem add_neg_hom {G H : AbGrp} (a : AddHom G H) :
    addHom a (negHom a) = zeroHom G H :=
  ext fun _ => H.add_neg _

theorem neg_add_hom {G H : AbGrp} (a : AddHom G H) :
    addHom (negHom a) a = zeroHom G H :=
  ext fun _ => H.neg_add _

theorem neg_neg_hom {G H : AbGrp} (a : AddHom G H) :
    negHom (negHom a) = a :=
  ext fun _ => H.neg_neg _

theorem neg_zero_hom (G H : AbGrp) :
    negHom (zeroHom G H) = zeroHom G H :=
  ext fun _ => H.neg_zero

theorem neg_add_dist_hom {G H : AbGrp} (a b : AddHom G H) :
    negHom (addHom a b) = addHom (negHom a) (negHom b) :=
  ext fun _ => H.neg_add_dist _ _

theorem eq_of_sub_eq_zero_hom {G H : AbGrp} {a b : AddHom G H}
    (h : subHom a b = zeroHom G H) : a = b :=
  ext fun x => H.eq_of_sub_eq_zero (congrArg (fun u => u.fn x) h)

theorem comp_assoc {G H K L : AbGrp} (h : AddHom K L) (g : AddHom H K) (f : AddHom G H) :
    comp (comp h g) f = comp h (comp g f) :=
  ext fun _ => rfl

theorem id_comp {G H : AbGrp} (f : AddHom G H) : comp (idHom H) f = f :=
  ext fun _ => rfl

theorem comp_id {G H : AbGrp} (f : AddHom G H) : comp f (idHom G) = f :=
  ext fun _ => rfl

theorem comp_zero {G H K : AbGrp} (g : AddHom H K) :
    comp g (zeroHom G H) = zeroHom G K :=
  ext fun _ => g.map_zero

theorem zero_comp {G H K : AbGrp} (f : AddHom G H) :
    comp (zeroHom H K) f = zeroHom G K :=
  ext fun _ => rfl

theorem comp_add {G H K : AbGrp} (h : AddHom H K) (f g : AddHom G H) :
    comp h (addHom f g) = addHom (comp h f) (comp h g) :=
  ext fun x => h.map_add (f.fn x) (g.fn x)

theorem add_comp {G H K : AbGrp} (g₁ g₂ : AddHom H K) (f : AddHom G H) :
    comp (addHom g₁ g₂) f = addHom (comp g₁ f) (comp g₂ f) :=
  ext fun _ => rfl

theorem comp_neg {G H K : AbGrp} (h : AddHom H K) (f : AddHom G H) :
    comp h (negHom f) = negHom (comp h f) :=
  ext fun x => h.map_neg (f.fn x)

theorem neg_comp {G H K : AbGrp} (g : AddHom H K) (f : AddHom G H) :
    comp (negHom g) f = negHom (comp g f) :=
  ext fun _ => rfl

theorem comp_sub {G H K : AbGrp} (h : AddHom H K) (f g : AddHom G H) :
    comp h (subHom f g) = subHom (comp h f) (comp h g) := by
  unfold subHom; rw [comp_add, comp_neg]

theorem sub_comp {G H K : AbGrp} (g₁ g₂ : AddHom H K) (f : AddHom G H) :
    comp (subHom g₁ g₂) f = subHom (comp g₁ f) (comp g₂ f) := by
  unfold subHom; rw [add_comp, neg_comp]

/-- Puissance n-ieme d'un endomorphisme u ∈ End(G). -/
def powEnd {G : AbGrp} (u : AddHom G G) : Nat → AddHom G G
  | 0 => idHom G
  | n + 1 => comp u (powEnd u n)

theorem powEnd_comm {G : AbGrp} (u : AddHom G G) :
    ∀ n, comp (powEnd u n) u = comp u (powEnd u n)
  | 0 => by rw [powEnd, id_comp, comp_id]
  | n + 1 => by rw [powEnd, comp_assoc, powEnd_comm u n]

theorem powEnd_neg_zero {G : AbGrp} {u : AddHom G G} {n : Nat}
    (h : powEnd u n = zeroHom G G) :
    powEnd (negHom u) n = zeroHom G G := by
  have hrel : ∀ k, powEnd (negHom u) k = powEnd u k ∨ powEnd (negHom u) k = negHom (powEnd u k) := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rcases ih with h1 | h2
      · right; rw [powEnd, h1, neg_comp]; rfl
      · left; rw [powEnd, h2, neg_comp, comp_neg, neg_neg_hom]; rfl
  rcases hrel n with h1 | h2
  · rw [h1, h]
  · rw [h2, h, neg_zero_hom]

/-- Serie geometrique tronquee geomSum u n = 1 + u + u² + ... + u^{n-1}. -/
def geomSum {G : AbGrp} (u : AddHom G G) : Nat → AddHom G G
  | 0 => zeroHom G G
  | n + 1 => addHom (idHom G) (comp u (geomSum u n))

theorem geomSum_succ_right {G : AbGrp} (u : AddHom G G) :
    ∀ n, geomSum u (n + 1) = addHom (geomSum u n) (powEnd u n)
  | 0 => by
    change addHom (idHom G) (comp u (zeroHom G G)) = addHom (zeroHom G G) (idHom G)
    rw [comp_zero, add_zero_hom, zero_add_hom]
  | n + 1 => by
    change addHom (idHom G) (comp u (geomSum u (n + 1))) =
      addHom (addHom (idHom G) (comp u (geomSum u n))) (comp u (powEnd u n))
    rw [geomSum_succ_right u n, comp_add, add_assoc_hom]

theorem geomSum_comm {G : AbGrp} (u : AddHom G G) :
    ∀ n, comp u (geomSum u n) = comp (geomSum u n) u
  | 0 => by rw [geomSum, comp_zero, zero_comp]
  | n + 1 => by
    rw [geomSum, comp_add, add_comp, comp_id, id_comp, comp_assoc, geomSum_comm u n, ← comp_assoc]

theorem geomSum_intertwine {G H : AbGrp} (a : AddHom G H) (b : AddHom H G) :
    ∀ n, comp a (geomSum (comp b a) n) = comp (geomSum (comp a b) n) a
  | 0 => by rw [geomSum, geomSum, comp_zero, zero_comp]
  | n + 1 => by
    rw [geomSum, geomSum, comp_add, add_comp, comp_id, id_comp]
    congr 1
    rw [← comp_assoc a (comp b a), ← comp_assoc a b a, comp_assoc (comp a b) a,
        geomSum_intertwine a b n, ← comp_assoc]

theorem powEnd_intertwine {G H : AbGrp} (a : AddHom G H) (b : AddHom H G) :
    ∀ n, comp a (powEnd (comp b a) n) = comp (powEnd (comp a b) n) a
  | 0 => by rw [powEnd, powEnd, comp_id, id_comp]
  | n + 1 => by
    rw [powEnd, powEnd, ← comp_assoc a (comp b a), ← comp_assoc a b a,
        comp_assoc (comp a b) a, powEnd_intertwine a b n, ← comp_assoc]

/-- Identite telescopique : (1 - u) ∘ geomSum u n = 1 - u^n. -/
theorem one_sub_comp_geomSum {G : AbGrp} (u : AddHom G G) (n : Nat) :
    subHom (geomSum u n) (comp u (geomSum u n)) = subHom (idHom G) (powEnd u n) := by
  cases n with
  | zero =>
    change subHom (zeroHom G G) (comp u (zeroHom G G)) = subHom (idHom G) (idHom G)
    unfold subHom
    rw [comp_zero, neg_zero_hom, add_zero_hom, add_neg_hom]
  | succ m =>
    have h2 : comp u (geomSum u (m + 1)) = addHom (comp u (geomSum u m)) (powEnd u (m + 1)) := by
      rw [geomSum_succ_right u m, comp_add]; rfl
    unfold subHom
    rw [h2]
    change addHom (addHom (idHom G) (comp u (geomSum u m)))
                  (negHom (addHom (comp u (geomSum u m)) (powEnd u (m + 1)))) = _
    rw [neg_add_dist_hom, ← add_assoc_hom,
        add_assoc_hom (idHom G), add_neg_hom, add_zero_hom]

/-- Si u^N = 0, alors S = geomSum (-u) N satisfait S + u ∘ S = 1 et S + S ∘ u = 1. -/
theorem geomSum_neg_inv_left {G : AbGrp} {u : AddHom G G} {N : Nat}
    (hnilp : powEnd u N = zeroHom G G) :
    addHom (geomSum (negHom u) N) (comp u (geomSum (negHom u) N)) = idHom G := by
  have ht := one_sub_comp_geomSum (negHom u) N
  rw [powEnd_neg_zero hnilp] at ht
  unfold subHom at ht
  rw [neg_comp, neg_neg_hom, neg_zero_hom, add_zero_hom] at ht
  exact ht

theorem geomSum_neg_inv_right {G : AbGrp} {u : AddHom G G} {N : Nat}
    (hnilp : powEnd u N = zeroHom G G) :
    addHom (geomSum (negHom u) N) (comp (geomSum (negHom u) N) u) = idHom G := by
  have h := geomSum_neg_inv_left hnilp
  have hc : comp u (geomSum (negHom u) N) = comp (geomSum (negHom u) N) u := by
    have hc' := geomSum_comm (negHom u) N
    rw [neg_comp, comp_neg] at hc'
    have hc'' := congrArg negHom hc'
    rw [neg_neg_hom, neg_neg_hom] at hc''
    exact hc''
  rw [← hc]; exact h

end AddHom

/-! ### 4. Lemme de Perturbation Fondamental (Basic Perturbation Lemma, Brown 1967) -/

open AddHom

/--
  Donnees d'une reduction algebrique (retractation par deformation forte)
  (f, g, h) : (C, d) ⇒ (Ĉ, d̂) satisfaisant les conditions annexes de Shih/Rubio-Sergeraert.
  (S'applique a tout complexe gradue vu comme somme directe C = ⊕_n C_n.)
-/
structure AlgReduction (C C_hat : AbGrp) where
  d : AddHom C C
  d_hat : AddHom C_hat C_hat
  f : AddHom C C_hat
  g : AddHom C_hat C
  h : AddHom C C
  dd : comp d d = zeroHom C C
  dd_hat : comp d_hat d_hat = zeroHom C_hat C_hat
  f_chain : comp f d = comp d_hat f
  g_chain : comp d g = comp g d_hat
  fg : comp f g = idHom C_hat
  htpy : addHom (comp d h) (comp h d) = subHom (idHom C) (comp g f)
  -- Conditions annexes (side conditions)
  fh : comp f h = zeroHom C C_hat
  hg : comp h g = zeroHom C_hat C
  hh : comp h h = zeroHom C C

/--
  Perturbation nilpotente δ sur (C, d) : (d + δ)² = 0 et (δ h)^N = 0.
-/
structure NilpotentPerturbation {C C_hat : AbGrp} (R : AlgReduction C C_hat) where
  δ : AddHom C C
  d_pert_sq : comp (addHom R.d δ) (addHom R.d δ) = zeroHom C C
  N : Nat
  nilp : powEnd (comp δ R.h) N = zeroHom C C

namespace NilpotentPerturbation

/-- S₁ = ∑_{k=0}^{N-1} (-δ h)^k. -/
def S₁ {C C_hat : AbGrp} {R : AlgReduction C C_hat} (P : NilpotentPerturbation R) :
    AddHom C C :=
  geomSum (negHom (comp P.δ R.h)) P.N

/-- S₂ = ∑_{k=0}^{N} (-h δ)^k (longueur N+1 car (h δ)^{N+1} = h (δ h)^N δ = 0). -/
def S₂ {C C_hat : AbGrp} {R : AlgReduction C C_hat} (P : NilpotentPerturbation R) :
    AddHom C C :=
  geomSum (negHom (comp R.h P.δ)) (P.N + 1)

/-- Operateur somme Φ = S₁ ∘ δ = δ ∘ S₂. -/
def phi {C C_hat : AbGrp} {R : AlgReduction C C_hat} (P : NilpotentPerturbation R) :
    AddHom C C :=
  comp P.S₁ P.δ

theorem nilp_hδ {C C_hat : AbGrp} {R : AlgReduction C C_hat} (P : NilpotentPerturbation R) :
    powEnd (comp R.h P.δ) (P.N + 1) = zeroHom C C := by
  change comp (comp R.h P.δ) (powEnd (comp R.h P.δ) P.N) = zeroHom C C
  rw [comp_assoc R.h P.δ, powEnd_intertwine P.δ R.h P.N, ← comp_assoc R.h, P.nilp,
      comp_zero, zero_comp]

theorem S₁_eq_sub_left {C C_hat : AbGrp} {R : AlgReduction C C_hat} (P : NilpotentPerturbation R) :
    P.S₁ = subHom (idHom C) (comp (comp P.δ R.h) P.S₁) := by
  have h := geomSum_neg_inv_left P.nilp
  apply eq_of_sub_eq_zero_hom
  unfold subHom S₁
  rw [neg_add_dist_hom, neg_neg_hom, ← add_assoc_hom,
      add_assoc_hom, add_comm_hom (negHom (idHom C)), ← add_assoc_hom, h, add_neg_hom]

theorem S₁_eq_sub_right {C C_hat : AbGrp} {R : AlgReduction C C_hat} (P : NilpotentPerturbation R) :
    P.S₁ = subHom (idHom C) (comp P.phi R.h) := by
  have h := geomSum_neg_inv_right P.nilp
  apply eq_of_sub_eq_zero_hom
  unfold subHom phi S₁
  rw [neg_add_dist_hom, neg_neg_hom, comp_assoc, ← add_assoc_hom,
      add_assoc_hom, add_comm_hom (negHom (idHom C)), ← add_assoc_hom, h, add_neg_hom]

theorem S₂_eq_sub_left {C C_hat : AbGrp} {R : AlgReduction C C_hat} (P : NilpotentPerturbation R) :
    P.S₂ = subHom (idHom C) (comp (comp R.h P.δ) P.S₂) := by
  have h := geomSum_neg_inv_left P.nilp_hδ
  apply eq_of_sub_eq_zero_hom
  unfold subHom S₂
  rw [neg_add_dist_hom, neg_neg_hom, ← add_assoc_hom,
      add_assoc_hom, add_comm_hom (negHom (idHom C)), ← add_assoc_hom, h, add_neg_hom]

theorem δ_S₂_eq_phi {C C_hat : AbGrp} {R : AlgReduction C C_hat} (P : NilpotentPerturbation R) :
    comp P.δ P.S₂ = P.phi := by
  unfold S₂ phi S₁
  have hneg1 : negHom (comp R.h P.δ) = comp (negHom R.h) P.δ := (neg_comp R.h P.δ).symm
  have hneg2 : negHom (comp P.δ R.h) = comp P.δ (negHom R.h) := (comp_neg P.δ R.h).symm
  rw [hneg1, geomSum_intertwine P.δ (negHom R.h) (P.N + 1), ← hneg2,
      geomSum_succ_right _ P.N, powEnd_neg_zero P.nilp, add_zero_hom]

theorem h_S₁_eq_S₂_h {C C_hat : AbGrp} {R : AlgReduction C C_hat} (P : NilpotentPerturbation R) :
    comp R.h P.S₁ = comp P.S₂ R.h := by
  unfold S₁ S₂
  have hneg1 : negHom (comp P.δ R.h) = comp (negHom P.δ) R.h := (neg_comp P.δ R.h).symm
  have hneg2 : negHom (comp R.h P.δ) = comp R.h (negHom P.δ) := (comp_neg R.h P.δ).symm
  rw [hneg1, geomSum_intertwine R.h (negHom P.δ) P.N, ← hneg2]
  rw [geomSum_succ_right _ P.N, add_comp]
  have hlast : comp (powEnd (negHom (comp R.h P.δ)) P.N) R.h = zeroHom C C := by
    rw [hneg2, ← powEnd_intertwine R.h (negHom P.δ) P.N, ← hneg1,
        powEnd_neg_zero P.nilp, comp_zero]
  rw [hlast, add_zero_hom]

theorem S₂_eq_sub_hphi {C C_hat : AbGrp} {R : AlgReduction C C_hat} (P : NilpotentPerturbation R) :
    P.S₂ = subHom (idHom C) (comp R.h P.phi) := by
  rw [P.S₂_eq_sub_left, comp_assoc, P.δ_S₂_eq_phi]

theorem h_S₁_eq_h_sub_hphih {C C_hat : AbGrp} {R : AlgReduction C C_hat}
    (P : NilpotentPerturbation R) :
    comp R.h P.S₁ = subHom R.h (comp R.h (comp P.phi R.h)) := by
  rw [P.S₁_eq_sub_right, comp_sub, comp_id]

/-- Identite fondamentale du BPL : d Φ + Φ d + Φ g f Φ = 0. -/
theorem phi_fundamental {C C_hat : AbGrp} {R : AlgReduction C C_hat}
    (P : NilpotentPerturbation R) :
    addHom (addHom (comp R.d P.phi) (comp P.phi R.d))
           (comp P.phi (comp R.g (comp R.f P.phi))) =
      zeroHom C C := by
  have hdd : addHom (addHom (comp R.d P.δ) (comp P.δ R.d)) (comp P.δ P.δ) = zeroHom C C := by
    have h := P.d_pert_sq
    rw [comp_add, add_comp, add_comp, R.dd, zero_add_hom, ← add_assoc_hom,
        add_comm_hom (comp P.δ R.d) (comp R.d P.δ)] at h
    exact h
  have h0 : comp P.S₁ (comp (addHom (addHom (comp R.d P.δ) (comp P.δ R.d)) (comp P.δ P.δ)) P.S₂) =
      zeroHom C C := by
    rw [hdd, zero_comp, comp_zero]
  rw [add_comp, add_comp, comp_add, comp_add] at h0
  have t1 : comp P.S₁ (comp (comp R.d P.δ) P.S₂) =
      subHom (comp R.d P.phi) (comp P.phi (comp (comp R.h R.d) P.phi)) := by
    rw [comp_assoc R.d P.δ P.S₂, P.δ_S₂_eq_phi, P.S₁_eq_sub_right, sub_comp, id_comp,
        comp_assoc P.phi R.h, comp_assoc R.h R.d P.phi]
  have t2 : comp P.S₁ (comp (comp P.δ R.d) P.S₂) =
      subHom (comp P.phi R.d) (comp P.phi (comp (comp R.d R.h) P.phi)) := by
    rw [← comp_assoc P.S₁ (comp P.δ R.d), ← comp_assoc P.S₁ P.δ R.d]
    change comp (comp P.phi R.d) P.S₂ = _
    rw [P.S₂_eq_sub_hphi, comp_sub, comp_id, comp_assoc P.phi R.d, comp_assoc R.d R.h P.phi]
  have t3 : comp P.S₁ (comp (comp P.δ P.δ) P.S₂) = comp P.phi P.phi := by
    rw [comp_assoc P.δ P.δ P.S₂, P.δ_S₂_eq_phi, ← comp_assoc P.S₁ P.δ P.phi]; rfl
  rw [t1, t2, t3] at h0
  have hhd : addHom (comp R.h R.d) (comp R.d R.h) = subHom (idHom C) (comp R.g R.f) := by
    rw [add_comm_hom]; exact R.htpy
  have hcombine :
      addHom (comp P.phi (comp (comp R.h R.d) P.phi)) (comp P.phi (comp (comp R.d R.h) P.phi)) =
        subHom (comp P.phi P.phi) (comp P.phi (comp R.g (comp R.f P.phi))) := by
    rw [← comp_add, ← add_comp, hhd, sub_comp, id_comp, comp_sub, comp_assoc R.g R.f P.phi]
  refine ext fun x => ?_
  have hx := congrArg (fun u => u.fn x) h0
  have hcx := congrArg (fun u => u.fn x) hcombine
  dsimp [addHom, subHom, negHom, zeroHom] at hx hcx ⊢
  have hrearr :
      C.add (C.add (C.add ((comp R.d P.phi).fn x)
                          (C.neg ((comp P.phi (comp (comp R.h R.d) P.phi)).fn x)))
                   (C.add ((comp P.phi R.d).fn x)
                          (C.neg ((comp P.phi (comp (comp R.d R.h) P.phi)).fn x))))
            ((comp P.phi P.phi).fn x) =
      C.add (C.add ((comp R.d P.phi).fn x) ((comp P.phi R.d).fn x))
            (C.add (C.neg (C.add ((comp P.phi (comp (comp R.h R.d) P.phi)).fn x)
                                 ((comp P.phi (comp (comp R.d R.h) P.phi)).fn x)))
                   ((comp P.phi P.phi).fn x)) := by
    rw [C.neg_add_dist]
    let a := (comp R.d P.phi).fn x
    let b := (comp P.phi R.d).fn x
    let p := C.neg ((comp P.phi (comp (comp R.h R.d) P.phi)).fn x)
    let q := C.neg ((comp P.phi (comp (comp R.d R.h) P.phi)).fn x)
    let r := (comp P.phi P.phi).fn x
    change C.add (C.add (C.add a p) (C.add b q)) r = C.add (C.add a b) (C.add (C.add p q) r)
    rw [C.add_assoc a p, ← C.add_assoc p b q, C.add_comm p b, C.add_assoc b p q,
        ← C.add_assoc a b (C.add p q), C.add_assoc (C.add a b)]
  rw [hrearr, hcx] at hx
  have hsimp :
      C.add (C.neg (C.add ((comp P.phi P.phi).fn x)
                          (C.neg ((comp P.phi (comp R.g (comp R.f P.phi))).fn x))))
            ((comp P.phi P.phi).fn x) =
      (comp P.phi (comp R.g (comp R.f P.phi))).fn x := by
    let r := (comp P.phi P.phi).fn x
    let s := (comp P.phi (comp R.g (comp R.f P.phi))).fn x
    change C.add (C.neg (C.add r (C.neg s))) r = s
    rw [C.neg_add_dist, C.neg_neg s, C.add_comm (C.neg r) s, C.add_assoc s (C.neg r) r,
        C.neg_add, C.add_zero]
  rw [hsimp] at hx
  exact hx

/-- Donnees perturbees du Basic Perturbation Lemma. -/
def d_hat_pert {C C_hat : AbGrp} {R : AlgReduction C C_hat} (P : NilpotentPerturbation R) :
    AddHom C_hat C_hat :=
  addHom R.d_hat (comp R.f (comp P.phi R.g))

def f_pert {C C_hat : AbGrp} {R : AlgReduction C C_hat} (P : NilpotentPerturbation R) :
    AddHom C C_hat :=
  comp R.f P.S₁

def g_pert {C C_hat : AbGrp} {R : AlgReduction C C_hat} (P : NilpotentPerturbation R) :
    AddHom C_hat C :=
  comp P.S₂ R.g

def h_pert {C C_hat : AbGrp} {R : AlgReduction C C_hat} (P : NilpotentPerturbation R) :
    AddHom C C :=
  comp R.h P.S₁

theorem f_pert_eq {C C_hat : AbGrp} {R : AlgReduction C C_hat} (P : NilpotentPerturbation R) :
    P.f_pert = subHom R.f (comp R.f (comp P.phi R.h)) := by
  unfold f_pert; rw [P.S₁_eq_sub_right, comp_sub, comp_id]

theorem g_pert_eq {C C_hat : AbGrp} {R : AlgReduction C C_hat} (P : NilpotentPerturbation R) :
    P.g_pert = subHom R.g (comp R.h (comp P.phi R.g)) := by
  unfold g_pert; rw [P.S₂_eq_sub_hphi, sub_comp, id_comp, comp_assoc R.h P.phi R.g]

theorem h_pert_eq {C C_hat : AbGrp} {R : AlgReduction C C_hat} (P : NilpotentPerturbation R) :
    P.h_pert = comp P.S₂ R.h :=
  P.h_S₁_eq_S₂_h

/--
  THEOREME (Basic Perturbation Lemma, Brown 1967 / Rubio-Sergeraert) :
  Pour toute reduction algebrique R = (f, g, h) : (C, d) ⇒ (Ĉ, d̂) et toute
  perturbation nilpotente δ ((d + δ)² = 0 et (δ h)^N = 0), les formules explicites
  (d̂', f', g', h') forment a nouveau une reduction algebrique (C, d + δ) ⇒ (Ĉ, d̂')
  satisfaisant toutes les conditions annexes !
-/
def bpl_reduction {C C_hat : AbGrp} {R : AlgReduction C C_hat}
    (P : NilpotentPerturbation R) : AlgReduction C C_hat where
  d := addHom R.d P.δ
  d_hat := P.d_hat_pert
  f := P.f_pert
  g := P.g_pert
  h := P.h_pert
  dd := P.d_pert_sq
  dd_hat := by
    unfold d_hat_pert
    rw [comp_add, add_comp, add_comp, R.dd_hat, zero_add_hom]
    rw [← comp_assoc R.d_hat R.f, ← R.f_chain, comp_assoc R.f R.d,
        comp_assoc R.f (comp P.phi R.g) R.d_hat, comp_assoc P.phi R.g R.d_hat, ← R.g_chain,
        ← comp_assoc P.phi R.d R.g,
        comp_assoc R.f (comp P.phi R.g), comp_assoc P.phi R.g]
    have hfac :
        addHom (addHom (comp R.f (comp R.d (comp P.phi R.g)))
                       (comp R.f (comp (comp P.phi R.d) R.g)))
               (comp R.f (comp P.phi (comp R.g (comp R.f (comp P.phi R.g))))) =
        comp R.f (comp (addHom (addHom (comp R.d P.phi) (comp P.phi R.d))
                               (comp P.phi (comp R.g (comp R.f P.phi)))) R.g) := by
      rw [add_comp, add_comp, comp_add, comp_add, comp_assoc R.d P.phi R.g,
          comp_assoc P.phi (comp R.g (comp R.f P.phi)) R.g,
          comp_assoc R.g (comp R.f P.phi) R.g, comp_assoc R.f P.phi R.g]
    rw [← add_assoc_hom, add_comm_hom (comp R.f (comp (comp P.phi R.d) R.g)),
        hfac, P.phi_fundamental, zero_comp, comp_zero]
  f_chain := by
    apply eq_of_sub_eq_zero_hom
    rw [comp_add]
    have hfd : comp P.f_pert R.d =
        addHom (addHom (comp R.d_hat R.f) (negHom (comp R.f P.phi)))
               (addHom (comp R.f (comp P.phi (comp R.g R.f)))
                       (comp R.f (comp P.phi (comp R.d R.h)))) := by
      rw [P.f_pert_eq, sub_comp, R.f_chain, comp_assoc R.f (comp P.phi R.h) R.d,
          comp_assoc P.phi R.h R.d]
      have hhd : comp R.h R.d = subHom (subHom (idHom C) (comp R.g R.f)) (comp R.d R.h) := by
        apply eq_of_sub_eq_zero_hom
        have hht := R.htpy
        refine ext fun x => ?_
        have hx := congrArg (fun u => u.fn x) hht
        dsimp [addHom, subHom, negHom, zeroHom, idHom] at hx ⊢
        let a := (comp R.d R.h).fn x
        let b := (comp R.h R.d).fn x
        let c := C.add x (C.neg ((comp R.g R.f).fn x))
        change C.add a b = c at hx
        change C.add b (C.neg (C.add c (C.neg a))) = C.zero
        rw [← hx, C.add_assoc a b, C.add_comm b (C.neg a), ← C.add_assoc a (C.neg a),
            C.add_neg, C.zero_add, C.add_neg]
      rw [hhd, comp_sub, comp_sub, comp_sub, comp_sub, comp_id]
      refine ext fun x => ?_
      dsimp [addHom, subHom, negHom, idHom]
      let u1 := (comp R.d_hat R.f).fn x
      let u2 := (comp R.f P.phi).fn x
      let u3 := (comp R.f (comp P.phi (comp R.g R.f))).fn x
      let u4 := (comp R.f (comp P.phi (comp R.d R.h))).fn x
      change C_hat.add u1 (C_hat.neg (C_hat.add (C_hat.add u2 (C_hat.neg u3)) (C_hat.neg u4))) =
             C_hat.add (C_hat.add u1 (C_hat.neg u2)) (C_hat.add u3 u4)
      rw [C_hat.neg_add_dist, C_hat.neg_add_dist, C_hat.neg_neg u3, C_hat.neg_neg u4,
          ← C_hat.add_assoc u1, ← C_hat.add_assoc u1, C_hat.add_assoc (C_hat.add u1 (C_hat.neg u2))]
    have hfδ : comp P.f_pert P.δ = comp R.f P.phi := by
      unfold f_pert phi; rw [comp_assoc]
    have hrhs : comp P.d_hat_pert P.f_pert =
        addHom (addHom (comp R.d_hat R.f) (comp R.f (comp P.phi (comp R.g R.f))))
               (negHom (addHom (comp R.f (comp R.d (comp P.phi R.h)))
                               (comp R.f (comp P.phi (comp R.g (comp R.f (comp P.phi R.h))))))) := by
      unfold d_hat_pert
      rw [P.f_pert_eq, add_comp, comp_sub, comp_sub,
          ← comp_assoc R.d_hat R.f (comp P.phi R.h), ← R.f_chain,
          comp_assoc R.f R.d (comp P.phi R.h),
          comp_assoc R.f (comp P.phi R.g) R.f, comp_assoc P.phi R.g R.f,
          comp_assoc R.f (comp P.phi R.g), comp_assoc P.phi R.g]
      refine ext fun x => ?_
      dsimp [addHom, subHom, negHom]
      let a := (comp R.f R.d).fn x
      let b := (comp R.f (comp R.d (comp P.phi R.h))).fn x
      let c := (comp R.f (comp P.phi (comp R.g R.f))).fn x
      let e := (comp R.f (comp P.phi (comp R.g (comp R.f (comp P.phi R.h))))).fn x
      change C_hat.add (C_hat.add a (C_hat.neg b)) (C_hat.add c (C_hat.neg e)) =
             C_hat.add (C_hat.add a c) (C_hat.neg (C_hat.add b e))
      rw [C_hat.neg_add_dist, C_hat.add_assoc a, ← C_hat.add_assoc (C_hat.neg b) c,
          C_hat.add_comm (C_hat.neg b) c, C_hat.add_assoc c, ← C_hat.add_assoc a c]
    rw [hfd, hfδ, hrhs]
    have hzero : comp R.f (comp (addHom (addHom (comp R.d P.phi) (comp P.phi R.d))
                                        (comp P.phi (comp R.g (comp R.f P.phi)))) R.h) =
        zeroHom C C_hat := by
      rw [P.phi_fundamental, zero_comp, comp_zero]
    rw [add_comp, add_comp, comp_add, comp_add, comp_assoc R.d P.phi R.h,
        comp_assoc P.phi R.d R.h, comp_assoc P.phi (comp R.g (comp R.f P.phi)) R.h,
        comp_assoc R.g (comp R.f P.phi) R.h, comp_assoc R.f P.phi R.h] at hzero
    refine ext fun x => ?_
    have hz := congrArg (fun u => u.fn x) hzero
    dsimp [addHom, subHom, negHom, zeroHom] at hz ⊢
    let u1 := (comp R.d_hat R.f).fn x
    let u2 := (comp R.f P.phi).fn x
    let u3 := (comp R.f (comp P.phi (comp R.g R.f))).fn x
    let p := (comp R.f (comp R.d (comp P.phi R.h))).fn x
    let q := (comp R.f (comp P.phi (comp R.d R.h))).fn x
    let r := (comp R.f (comp P.phi (comp R.g (comp R.f (comp P.phi R.h))))).fn x
    change C_hat.add (C_hat.add (C_hat.add (C_hat.add u1 (C_hat.neg u2)) (C_hat.add u3 q)) u2)
                     (C_hat.neg (C_hat.add (C_hat.add u1 u3) (C_hat.neg (C_hat.add p r)))) =
           C_hat.zero
    have hlhs :
        C_hat.add (C_hat.add (C_hat.add u1 (C_hat.neg u2)) (C_hat.add u3 q)) u2 =
        C_hat.add (C_hat.add u1 u3) q := by
      rw [C_hat.add_assoc u1 (C_hat.neg u2), C_hat.add_assoc u1 (C_hat.add (C_hat.neg u2) (C_hat.add u3 q)),
          C_hat.add_comm (C_hat.neg u2) (C_hat.add u3 q), C_hat.add_assoc (C_hat.add u3 q),
          C_hat.neg_add, C_hat.add_zero, ← C_hat.add_assoc u1 u3 q]
    rw [hlhs, C_hat.neg_add_dist, C_hat.neg_neg,
        C_hat.add_assoc (C_hat.add u1 u3) q,
        C_hat.add_comm q (C_hat.add (C_hat.neg (C_hat.add u1 u3)) (C_hat.add p r)),
        ← C_hat.add_assoc (C_hat.add u1 u3) (C_hat.add (C_hat.neg (C_hat.add u1 u3)) (C_hat.add p r)),
        ← C_hat.add_assoc (C_hat.add u1 u3) (C_hat.neg (C_hat.add u1 u3)),
        C_hat.add_neg, C_hat.zero_add,
        C_hat.add_assoc p r q, C_hat.add_comm r q, ← C_hat.add_assoc p q r]
    exact hz
  g_chain := by
    apply eq_of_sub_eq_zero_hom
    rw [add_comp]
    have hdg : comp R.d P.g_pert =
        addHom (addHom (comp R.g R.d_hat) (negHom (comp P.phi R.g)))
               (addHom (comp R.g (comp R.f (comp P.phi R.g)))
                       (comp R.h (comp R.d (comp P.phi R.g)))) := by
      rw [P.g_pert_eq, comp_sub, R.g_chain, ← comp_assoc R.d R.h (comp P.phi R.g)]
      have hdh : comp R.d R.h = subHom (subHom (idHom C) (comp R.g R.f)) (comp R.h R.d) := by
        apply eq_of_sub_eq_zero_hom
        have hht := R.htpy
        refine ext fun x => ?_
        have hx := congrArg (fun u => u.fn x) hht
        dsimp [addHom, subHom, negHom, zeroHom, idHom] at hx ⊢
        let a := (comp R.d R.h).fn x
        let b := (comp R.h R.d).fn x
        let c := C.add x (C.neg ((comp R.g R.f).fn x))
        change C.add a b = c at hx
        change C.add a (C.neg (C.add c (C.neg b))) = C.zero
        rw [← hx, C.add_assoc a b, C.add_neg, C.add_zero, C.add_neg]
      rw [hdh, sub_comp, sub_comp, id_comp, comp_assoc R.g R.f, comp_assoc R.h R.d]
      refine ext fun x => ?_
      dsimp [addHom, subHom, negHom, idHom]
      let u1 := (comp R.g R.d_hat).fn x
      let u2 := (comp P.phi R.g).fn x
      let u3 := (comp R.g (comp R.f (comp P.phi R.g))).fn x
      let u4 := (comp R.h (comp R.d (comp P.phi R.g))).fn x
      change C.add u1 (C.neg (C.add (C.add u2 (C.neg u3)) (C.neg u4))) =
             C.add (C.add u1 (C.neg u2)) (C.add u3 u4)
      rw [C.neg_add_dist, C.neg_add_dist, C.neg_neg u3, C.neg_neg u4,
          ← C.add_assoc u1, ← C.add_assoc u1, C.add_assoc (C.add u1 (C.neg u2))]
    have hδg : comp P.δ P.g_pert = comp P.phi R.g := by
      unfold g_pert; rw [← comp_assoc P.δ P.S₂ R.g, P.δ_S₂_eq_phi]
    have hrhs : comp P.g_pert P.d_hat_pert =
        addHom (addHom (comp R.g R.d_hat) (comp R.g (comp R.f (comp P.phi R.g))))
               (negHom (addHom (comp R.h (comp P.phi (comp R.d R.g)))
                               (comp R.h (comp P.phi (comp R.g (comp R.f (comp P.phi R.g))))))) := by
      unfold d_hat_pert
      rw [P.g_pert_eq, comp_add, sub_comp, sub_comp,
          comp_assoc R.h (comp P.phi R.g) R.d_hat, comp_assoc P.phi R.g R.d_hat, ← R.g_chain,
          comp_assoc R.h (comp P.phi R.g), comp_assoc P.phi R.g]
      refine ext fun x => ?_
      dsimp [addHom, subHom, negHom]
      let a := (comp R.d R.g).fn x
      let b := (comp R.h (comp P.phi (comp R.d R.g))).fn x
      let c := (comp R.g (comp R.f (comp P.phi R.g))).fn x
      let e := (comp R.h (comp P.phi (comp R.g (comp R.f (comp P.phi R.g))))).fn x
      change C.add (C.add a (C.neg b)) (C.add c (C.neg e)) =
             C.add (C.add a c) (C.neg (C.add b e))
      rw [C.neg_add_dist, C.add_assoc a, ← C.add_assoc (C.neg b) c,
          C.add_comm (C.neg b) c, C.add_assoc c, ← C.add_assoc a c]
    rw [hdg, hδg, hrhs]
    have hzero : comp R.h (comp (addHom (addHom (comp R.d P.phi) (comp P.phi R.d))
                                        (comp P.phi (comp R.g (comp R.f P.phi)))) R.g) =
        zeroHom C_hat C := by
      rw [P.phi_fundamental, zero_comp, comp_zero]
    rw [add_comp, add_comp, comp_add, comp_add, comp_assoc R.d P.phi R.g,
        comp_assoc P.phi R.d R.g, comp_assoc P.phi (comp R.g (comp R.f P.phi)) R.g,
        comp_assoc R.g (comp R.f P.phi) R.g, comp_assoc R.f P.phi R.g] at hzero
    refine ext fun x => ?_
    have hz := congrArg (fun u => u.fn x) hzero
    dsimp [addHom, subHom, negHom, zeroHom] at hz ⊢
    let u1 := (comp R.g R.d_hat).fn x
    let u2 := (comp P.phi R.g).fn x
    let u3 := (comp R.g (comp R.f (comp P.phi R.g))).fn x
    let p := (comp R.h (comp R.d (comp P.phi R.g))).fn x
    let q := (comp R.h (comp P.phi (comp R.d R.g))).fn x
    let r := (comp R.h (comp P.phi (comp R.g (comp R.f (comp P.phi R.g))))).fn x
    change C.add (C.add (C.add (C.add u1 (C.neg u2)) (C.add u3 p)) u2)
                 (C.neg (C.add (C.add u1 u3) (C.neg (C.add q r)))) = C.zero
    have hlhs :
        C.add (C.add (C.add u1 (C.neg u2)) (C.add u3 p)) u2 =
        C.add (C.add u1 u3) p := by
      rw [C.add_assoc u1 (C.neg u2), C.add_assoc u1 (C.add (C.neg u2) (C.add u3 p)),
          C.add_comm (C.neg u2) (C.add u3 p), C.add_assoc (C.add u3 p),
          C.neg_add, C.add_zero, ← C.add_assoc u1 u3 p]
    rw [hlhs, C.neg_add_dist, C.neg_neg,
        C.add_assoc (C.add u1 u3) p,
        C.add_comm p (C.add (C.neg (C.add u1 u3)) (C.add q r)),
        ← C.add_assoc (C.add u1 u3) (C.add (C.neg (C.add u1 u3)) (C.add q r)),
        ← C.add_assoc (C.add u1 u3) (C.neg (C.add u1 u3)),
        C.add_neg, C.zero_add, C.add_comm (C.add q r) p, ← C.add_assoc p q r]
    exact hz
  fg := by
    rw [P.f_pert_eq, P.g_pert_eq, sub_comp, comp_sub, comp_sub, R.fg]
    have h1 : comp R.f (comp R.h (comp P.phi R.g)) = zeroHom C_hat C_hat := by
      rw [← comp_assoc R.f R.h, R.fh, zero_comp]
    have h2 : comp (comp R.f (comp P.phi R.h)) R.g = zeroHom C_hat C_hat := by
      rw [comp_assoc R.f, comp_assoc P.phi R.h R.g, R.hg, comp_zero, comp_zero]
    have h3 : comp (comp R.f (comp P.phi R.h)) (comp R.h (comp P.phi R.g)) = zeroHom C_hat C_hat := by
      rw [comp_assoc R.f, comp_assoc P.phi, ← comp_assoc R.h R.h, R.hh, zero_comp,
          comp_zero, comp_zero]
    rw [h1, h2, h3]
    unfold subHom
    rw [neg_zero_hom, add_zero_hom, add_zero_hom, neg_zero_hom, add_zero_hom]
  htpy := by
    rw [add_comp, comp_add]
    have hdh' : comp R.d P.h_pert = subHom (comp R.d R.h) (comp (comp R.d R.h) (comp P.phi R.h)) := by
      unfold h_pert
      rw [P.h_S₁_eq_h_sub_hphih, comp_sub, ← comp_assoc R.d R.h (comp P.phi R.h)]
    have hh'd : comp P.h_pert R.d = subHom (comp R.h R.d) (comp (comp R.h P.phi) (comp R.h R.d)) := by
      unfold h_pert
      rw [P.h_S₁_eq_h_sub_hphih, sub_comp, comp_assoc R.h P.phi (comp R.h R.d),
          comp_assoc R.h (comp P.phi R.h) R.d, comp_assoc P.phi R.h R.d]
    have hδh' : comp P.δ P.h_pert = comp P.phi R.h := by
      rw [P.h_pert_eq, ← comp_assoc P.δ P.S₂ R.h, P.δ_S₂_eq_phi]
    have hh'δ : comp P.h_pert P.δ = comp R.h P.phi := by
      unfold h_pert phi; rw [comp_assoc]
    rw [hdh', hh'd, hδh', hh'δ]
    have h1_dh : subHom (idHom C) (comp R.d R.h) = addHom (comp R.g R.f) (comp R.h R.d) := by
      have hht := R.htpy
      refine ext fun x => ?_
      have hx := congrArg (fun u => u.fn x) hht
      dsimp [addHom, subHom, negHom, idHom] at hx ⊢
      let a := (comp R.d R.h).fn x
      let b := (comp R.h R.d).fn x
      let gf := (comp R.g R.f).fn x
      have h1 := congrArg (fun t => C.add (C.add t gf) (C.neg a)) hx
      rw [C.add_assoc x (C.neg gf) gf, C.neg_add, C.add_zero] at h1
      rw [C.add_assoc a b gf, C.add_comm a (C.add b gf), C.add_assoc (C.add b gf) a (C.neg a),
          C.add_neg, C.add_zero, C.add_comm b gf] at h1
      exact h1.symm
    have h1_hd : subHom (idHom C) (comp R.h R.d) = addHom (comp R.g R.f) (comp R.d R.h) := by
      have hht := R.htpy
      refine ext fun x => ?_
      have hx := congrArg (fun u => u.fn x) hht
      dsimp [addHom, subHom, negHom, idHom] at hx ⊢
      let a := (comp R.d R.h).fn x
      let b := (comp R.h R.d).fn x
      let gf := (comp R.g R.f).fn x
      have h1 := congrArg (fun t => C.add (C.add t gf) (C.neg b)) hx
      rw [C.add_assoc x (C.neg gf) gf, C.neg_add, C.add_zero] at h1
      rw [C.add_comm a b, C.add_assoc b a gf, C.add_comm b (C.add a gf),
          C.add_assoc (C.add a gf) b (C.neg b), C.add_neg, C.add_zero, C.add_comm a gf] at h1
      exact h1.symm
    have hgf' : comp P.g_pert P.f_pert =
        addHom (subHom (comp R.g R.f) (comp R.g (comp R.f (comp P.phi R.h))))
               (subHom (comp R.h (comp P.phi (comp R.g (comp R.f (comp P.phi R.h)))))
                       (comp R.h (comp P.phi (comp R.g R.f)))) := by
      rw [P.g_pert_eq, P.f_pert_eq, sub_comp, comp_sub, comp_sub,
          comp_assoc R.h (comp P.phi R.g) R.f, comp_assoc P.phi R.g R.f,
          comp_assoc R.h (comp P.phi R.g) (comp R.f (comp P.phi R.h)),
          comp_assoc P.phi R.g (comp R.f (comp P.phi R.h))]
      refine ext fun x => ?_
      dsimp [addHom, subHom, negHom]
      let a := (comp R.g R.f).fn x
      let b := (comp R.g (comp R.f (comp P.phi R.h))).fn x
      let c := (comp R.h (comp P.phi (comp R.g R.f))).fn x
      let e := (comp R.h (comp P.phi (comp R.g (comp R.f (comp P.phi R.h))))).fn x
      change C.add (C.add a (C.neg b)) (C.neg (C.add c (C.neg e))) =
             C.add (C.add a (C.neg b)) (C.add e (C.neg c))
      rw [C.neg_add_dist, C.neg_neg e, C.add_comm (C.neg c) e]
    have hphi_hh : comp R.h (comp (addHom (addHom (comp R.d P.phi) (comp P.phi R.d))
                                          (comp P.phi (comp R.g (comp R.f P.phi)))) R.h) =
        zeroHom C C := by
      rw [P.phi_fundamental, zero_comp, comp_zero]
    rw [add_comp, add_comp, comp_add, comp_add, comp_assoc R.d P.phi R.h,
        comp_assoc P.phi R.d R.h, comp_assoc P.phi (comp R.g (comp R.f P.phi)) R.h,
        comp_assoc R.g (comp R.f P.phi) R.h, comp_assoc R.f P.phi R.h] at hphi_hh
    rw [hgf']
    have h_a : comp (subHom (idHom C) (comp R.d R.h)) (comp P.phi R.h) =
        addHom (comp R.g (comp R.f (comp P.phi R.h))) (comp R.h (comp R.d (comp P.phi R.h))) := by
      rw [h1_dh, add_comp, comp_assoc R.g R.f, comp_assoc R.h R.d]
    have h_b : comp (comp R.h P.phi) (subHom (idHom C) (comp R.h R.d)) =
        addHom (comp R.h (comp P.phi (comp R.g R.f))) (comp R.h (comp P.phi (comp R.d R.h))) := by
      rw [h1_hd, comp_add, comp_assoc R.h P.phi (comp R.g R.f), comp_assoc R.h P.phi (comp R.d R.h)]
    rw [sub_comp, id_comp] at h_a
    rw [comp_sub, comp_id] at h_b
    refine ext fun x => ?_
    have hhtx := congrArg (fun u => u.fn x) R.htpy
    have hax := congrArg (fun u => u.fn x) h_a
    have hbx := congrArg (fun u => u.fn x) h_b
    have hpx := congrArg (fun u => u.fn x) hphi_hh
    dsimp [addHom, subHom, negHom, zeroHom, idHom] at hhtx hax hbx hpx ⊢
    let dh := (comp R.d R.h).fn x
    let hd := (comp R.h R.d).fn x
    let dhΦh := (comp (comp R.d R.h) (comp P.phi R.h)).fn x
    let hΦhd := (comp (comp R.h P.phi) (comp R.h R.d)).fn x
    let Φh := (comp P.phi R.h).fn x
    let hΦ := (comp R.h P.phi).fn x
    let gf := (comp R.g R.f).fn x
    let gfΦh := (comp R.g (comp R.f (comp P.phi R.h))).fn x
    let hΦgf := (comp R.h (comp P.phi (comp R.g R.f))).fn x
    let hdΦh := (comp R.h (comp R.d (comp P.phi R.h))).fn x
    let hΦdh := (comp R.h (comp P.phi (comp R.d R.h))).fn x
    let hΦgfΦh := (comp R.h (comp P.phi (comp R.g (comp R.f (comp P.phi R.h))))).fn x
    have hgroup :
        C.add (C.add (C.add dh (C.neg dhΦh)) Φh) (C.add (C.add hd (C.neg hΦhd)) hΦ) =
        C.add (C.add dh hd) (C.add (C.add Φh (C.neg dhΦh)) (C.add hΦ (C.neg hΦhd))) := by
      rw [C.add_assoc dh (C.neg dhΦh) Φh, C.add_comm (C.neg dhΦh) Φh,
          C.add_assoc hd (C.neg hΦhd) hΦ, C.add_comm (C.neg hΦhd) hΦ,
          C.add_assoc dh, ← C.add_assoc (C.add Φh (C.neg dhΦh)) hd,
          C.add_comm (C.add Φh (C.neg dhΦh)) hd, C.add_assoc hd, ← C.add_assoc dh hd]
    change C.add (C.add (C.add dh (C.neg dhΦh)) Φh) (C.add (C.add hd (C.neg hΦhd)) hΦ) =
           C.add x (C.neg (C.add (C.add gf (C.neg gfΦh)) (C.add hΦgfΦh (C.neg hΦgf))))
    rw [hgroup, hhtx, hax, hbx]
    have hhd_neg : C.add hdΦh hΦdh = C.neg hΦgfΦh := by
      have h1 := congrArg (fun t => C.add t (C.neg hΦgfΦh)) hpx
      rw [C.add_assoc (C.add hdΦh hΦdh) hΦgfΦh (C.neg hΦgfΦh), C.add_neg, C.add_zero,
          C.zero_add] at h1
      exact h1
    rw [C.add_assoc gfΦh hdΦh, ← C.add_assoc hdΦh hΦgf hΦdh, C.add_comm hdΦh hΦgf,
        C.add_assoc hΦgf hdΦh hΦdh, hhd_neg,
        C.neg_add_dist, C.neg_add_dist, C.neg_add_dist, C.neg_neg gfΦh, C.neg_neg hΦgf]
    rw [C.add_assoc x (C.neg gf),
        C.add_comm (C.neg hΦgfΦh) hΦgf,
        ← C.add_assoc (C.neg gf) gfΦh]
  fh := by
    unfold h_pert
    rw [P.f_pert_eq, sub_comp, ← comp_assoc R.f R.h P.S₁, R.fh, zero_comp,
        comp_assoc R.f (comp P.phi R.h), comp_assoc P.phi R.h, ← comp_assoc R.h R.h P.S₁, R.hh,
        zero_comp, comp_zero, comp_zero]
    unfold subHom
    rw [neg_zero_hom, add_zero_hom]
  hg := by
    rw [P.h_pert_eq, P.g_pert_eq, comp_assoc P.S₂ R.h, comp_sub, R.hg,
        ← comp_assoc R.h R.h (comp P.phi R.g), R.hh, zero_comp]
    unfold subHom
    rw [neg_zero_hom, add_zero_hom, comp_zero]
  hh := by
    unfold h_pert
    conv => lhs; arg 1; rw [P.h_S₁_eq_S₂_h]
    rw [comp_assoc P.S₂ R.h (comp R.h P.S₁), ← comp_assoc R.h R.h P.S₁, R.hh, zero_comp, comp_zero]

end NilpotentPerturbation

end EffectiveHomology
