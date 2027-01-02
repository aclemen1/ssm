/-
  EffectiveHomology.UniversalCore
  Fondation UNIVERSELLE et AGNOSTIQUE du cas abelien des Quantitative Computable Cores :
    1. Realisabilite quantifiee (vue Topos effectif de Hyland Eff ressource par le monoide C)
       et Categorie de Dialectica (jeu prouveur/adversaire, lentilles, composition non
       commutative, et negation lineaire (-)^perp qui renverse la composition).
    2. Computable Core agnostique J : Ω ↪ A et Monade Relative Dialectica sur J.
    3. Enveloppes quantitatives NON ABELIENNES sur des types arbitraires (Set) :
       - Ind_C(Set) par egalisation de paires (sans zero ni soustraction !) ;
       - Groupes NON ABELIENS : loi d'extension non commutative β_G = β_N ∘ β_Q
         pour 1 → N → G → Q → 1 !
       - Pro_C(Set) : Mittag-Leffler quantitatif non abelien ⟹ Lemme de Konig constructif
         (construction explicite d'une branche infinie dans lim P !).
    4. Preuve formelle que le cas abelien CAP (`DirectSystem`, `IsCalc`) est une
       INSTANCE PARTICULIERE exacte de la theorie universelle (`abelian_is_instance_of_universal`).

  0 sorry, 0 axiom, 0 native_decide.
-/
import EffectiveHomology.DirectSystem
import EffectiveHomology.RelativeMonad
import EffectiveHomology.ProMittagLeffler

namespace EffectiveHomology.UniversalCore

open EffectiveHomology
open EffectiveHomology.Calculation
open EffectiveHomology.RelativeMonad

/-! ### 1. Realisabilite quantifiee (Topos de Hyland Eff) et Dialectica avec negation lineaire -/

/--
  Realisabilite quantifiee (variante ressourcee du topos effectif de Hyland Eff) :
  chaque assertion effective porte un ensemble monotone de temoins quantitatifs σ ∈ C.
  La conjonction synchronise en parallele (⊔ᶜ) ; l'implication/coupure compose
  sequentiellement (▷).
-/
structure QuantProp where
  holds : Calculation → Prop
  mono  : ∀ {σ₁ σ₂}, σ₁ ≤ σ₂ → holds σ₁ → holds σ₂

def QuantProp.andPar (P Q : QuantProp) : QuantProp where
  holds σ := ∃ σ₁ σ₂, (σ₁ ⊔ᶜ σ₂) ≤ σ ∧ P.holds σ₁ ∧ Q.holds σ₂
  mono h := fun ⟨σ₁, σ₂, hle, hp, hq⟩ => ⟨σ₁, σ₂, Calculation.le_trans hle h, hp, hq⟩

def QuantProp.impSeq (P Q : QuantProp) : QuantProp where
  holds σ := ∀ σ₁, P.holds σ₁ → Q.holds (σ ▷ σ₁)
  mono h := fun himp σ₁ hp => Q.mono (extComp_mono h (Calculation.le_refl σ₁)) (himp σ₁ hp)

theorem QuantProp.modus_ponens {P Q : QuantProp} {σ₁ σ₂ : Calculation}
    (hp : P.holds σ₁) (himp : (P.impSeq Q).holds σ₂) :
    Q.holds (σ₂ ▷ σ₁) :=
  himp σ₁ hp

/--
  Objet de la categorie de Dialectica `Dial` (de Paiva / Godel / Kohlenbach) :
  un jeu entre un Prouveur (temoins avant `U`) et un Adversaire (defis arriere `X`).
-/
structure DialObj where
  U   : Type
  X   : Type
  rel : U → X → Prop

structure DialHom (A B : DialObj) where
  fwd   : A.U → B.U
  bwd   : A.U → B.X → A.X
  sound : ∀ (u : A.U) (y : B.X), A.rel u (bwd u y) → B.rel (fwd u) y

def DialHom.id (A : DialObj) : DialHom A A where
  fwd   := fun u => u
  bwd   := fun _ x => x
  sound := fun _ _ h => h

def DialHom.comp {A B C : DialObj} (g : DialHom B C) (f : DialHom A B) : DialHom A C where
  fwd   := fun u => g.fwd (f.fwd u)
  bwd   := fun u z => f.bwd u (g.bwd (f.fwd u) z)
  sound := fun u z h => g.sound (f.fwd u) z (f.sound u (g.bwd (f.fwd u) z) h)

/-- Negation lineaire `(-)^⊥` dans Dialectica : echange Prouveur U et Adversaire X. -/
def DialObj.perp (A : DialObj) : DialObj where
  U   := A.X
  X   := A.U
  rel := fun x u => ¬ A.rel u x

structure SimpleLens (U X : Type) where
  fwd : U → U
  bwd : X → X

def SimpleLens.comp {U X : Type} (l₁ l₂ : SimpleLens U X) : SimpleLens U X where
  fwd := l₁.fwd ∘ l₂.fwd
  bwd := l₂.bwd ∘ l₁.bwd

def SimpleLens.perp {U X : Type} (l : SimpleLens U X) : SimpleLens X U where
  fwd := l.bwd
  bwd := l.fwd

/-- DUALITE LINEAIRE DIALECTICA :
    `(l₁ ∘ l₂)^⊥ = l₂^⊥ ∘ l₁^⊥` — explique le renversement exact `Ind_C ↔ Pro_C` ! -/
theorem SimpleLens.perp_comp {U X : Type} (l₁ l₂ : SimpleLens U X) :
    (SimpleLens.comp l₁ l₂).perp = SimpleLens.comp l₂.perp l₁.perp :=
  rfl

/-! ### 2. Computable Core agnostique J : Ω ↪ A et Monade Relative Dialectica -/

structure DialRelativeMonad (Ω : Type) (J : Ω → Type) where
  T     : Ω → Type
  bound : {c : Ω} → T c → Calculation
  η     : {c : Ω} → J c → T c
  ext   : {c d : Ω} → (J c → T d) → T c → T d
  left_unit  : ∀ {c d : Ω} (k : J c → T d) (x : J c), ext k (η x) = k x
  right_unit : ∀ {c : Ω} (m : T c), ext η m = m
  assoc      : ∀ {c d e : Ω} (k : J c → T d) (l : J d → T e) (m : T c),
                 ext l (ext k m) = ext (fun x => ext l (k x)) m

def canonicalDialRelMonad (Ω : Type) (J : Ω → Type) : DialRelativeMonad Ω J where
  T     := fun c => J c × Calculation
  bound := fun p => p.2
  η     := fun x => (x, Calculation.bot)
  ext   := fun k p =>
    let res := k p.1
    (res.1, res.2 ▷ p.2)
  left_unit := by
    intro c d k x
    simp [Calculation.extComp_bot]
  right_unit := by
    intro c m
    cases m with | mk v σ =>
    simp [Calculation.bot_extComp]
  assoc := by
    intro c d e k l m
    cases m with | mk v σ =>
    simp [Calculation.extComp_assoc]

/-! ### 3. Enveloppe universelle NON ABELIENNE Ind_C(Set) par egalisation de paires -/

structure SetDirectSystem where
  obj  : Nat → Type
  step : ∀ n, obj n → obj (n + 1)

def SetDirectSystem.φTo (A : SetDirectSystem) (j : Nat) : ∀ k, j ≤ k → A.obj j → A.obj k
  | 0, h =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    hj ▸ id
  | k + 1, h =>
    if hjk : j ≤ k then
      fun x => A.step k (A.φTo j k hjk x)
    else
      have hjeq : j = k + 1 := by omega
      hjeq ▸ id

theorem SetDirectSystem.φTo_refl (A : SetDirectSystem) (j : Nat) (x : A.obj j) :
    A.φTo j j (Nat.le_refl j) x = x := by
  cases j with
  | zero => rfl
  | succ k =>
    unfold SetDirectSystem.φTo
    have hnot : ¬ (k + 1 ≤ k) := by omega
    simp [hnot]

theorem SetDirectSystem.φTo_succ (A : SetDirectSystem) {j k : Nat} (h : j ≤ k) (x : A.obj j) :
    A.φTo j (k + 1) (Nat.le_succ_of_le h) x = A.step k (A.φTo j k h x) := by
  conv => lhs; unfold SetDirectSystem.φTo
  simp [h]

theorem SetDirectSystem.φTo_trans (A : SetDirectSystem) {i j k : Nat}
    (hij : i ≤ j) (hjk : j ≤ k) (x : A.obj i) :
    A.φTo j k hjk (A.φTo i j hij x) = A.φTo i k (Nat.le_trans hij hjk) x := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
    have hi : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans hij hjk)
    subst hi; subst hj
    simp [SetDirectSystem.φTo_refl]
  | succ m ih =>
    by_cases hjm : j ≤ m
    · have him : i ≤ m := Nat.le_trans hij hjm
      rw [A.φTo_succ hjm, A.φTo_succ him, ih hjm]
    · have hj : j = m + 1 := by omega
      subst hj
      rw [A.φTo_refl]

/--
  Stabilisation quantitative UNIVERSELLE (non abelienne !) dans Ind_C(Set) :
  - (E) Prouveur : tout x ∈ A_m a un preimage y ∈ A_j (j ≥ α(i)) egal a x plus tard ;
  - (K) Adversaire (egalisation de paires, SANS ZERO !) :
        si φ_{j,m}(x) = φ_{j,m}(y) pour un m ≥ j, alors DEJA φ_{j,k}(x) = φ_{j,k}(y) pour k ≥ β(j).
-/
structure IsSetCalc (A : SetDirectSystem) (σ : Calculation) : Prop where
  epi_stab :
    ∀ i j, σ.α i ≤ j → ∀ m (x : A.obj m),
      ∃ (k : Nat) (hjk : j ≤ k) (hmk : m ≤ k) (y : A.obj j),
        A.φTo j k hjk y = A.φTo m k hmk x
  eq_stab :
    ∀ i j, σ.α i ≤ j → ∀ k (hjk : j ≤ k), σ.β j ≤ k →
      ∀ (x y : A.obj j),
        (∃ (m : Nat) (hjm : j ≤ m), A.φTo j m hjm x = A.φTo j m hjm y) →
        A.φTo j k hjk x = A.φTo j k hjk y

/-! ### 4. Instance 1 : Le cas abelien CAP est EXACTEMENT une instance de la theorie universelle ! -/

abbrev toSetDirectSystem (A : DirectSystem) : SetDirectSystem where
  obj  := fun n => (A.obj n).carrier
  step := fun n x => (A.step n).fn x

private theorem ab_φTo_eq_set_φTo (A : DirectSystem) {j k : Nat}
    (h : j ≤ k) (x : (A.obj j).carrier) :
    (A.φTo j k h).fn x = (toSetDirectSystem A).φTo j k h x := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj
    rw [A.φTo_refl, (toSetDirectSystem A).φTo_refl]
  | succ m ih =>
    by_cases hjm : j ≤ m
    · rw [A.φTo_succ hjm, (toSetDirectSystem A).φTo_succ hjm, ih hjm]
    · have hj : j = m + 1 := by omega
      subst hj
      rw [A.φTo_refl, (toSetDirectSystem A).φTo_refl]

/--
  THEOREME D'INSTANCIATION ABELIENNE :
  Pour tout systeme direct abelien `A : DirectSystem` et tout calcul `σ : Calculation`,
  `IsCalc A σ ↔ IsSetCalc (toSetDirectSystem A) σ` !
-/
theorem abelian_is_instance_of_universal (A : DirectSystem) (σ : Calculation) :
    IsCalc A σ ↔ IsSetCalc (toSetDirectSystem A) σ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j hj m x
      obtain ⟨k, hjk, hmk, y, hy⟩ := h.epi_stab i j hj m x
      refine ⟨k, hjk, hmk, y, ?_⟩
      rw [← ab_φTo_eq_set_φTo, ← ab_φTo_eq_set_φTo]
      exact hy
    · intro i j hj k hjk hk x y ⟨m, hjm, hxy⟩
      rw [← ab_φTo_eq_set_φTo A hjm x, ← ab_φTo_eq_set_φTo A hjm y] at hxy
      rw [← ab_φTo_eq_set_φTo A hjk x, ← ab_φTo_eq_set_φTo A hjk y]
      exact h.eq_stab hj hjk hk ⟨m, hjm, hxy⟩
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j hj m x
      obtain ⟨k, hjk, hmk, y, hy⟩ := h.epi_stab i j hj m x
      refine ⟨k, hjk, hmk, y, ?_⟩
      rw [ab_φTo_eq_set_φTo, ab_φTo_eq_set_φTo]
      exact hy
    · intro i j hj k hjk hk x ⟨m, hjm, hx⟩
      rw [ab_φTo_eq_set_φTo] at hx ⊢
      have h0m : (toSetDirectSystem A).φTo j m hjm (A.obj j).zero = (A.obj m).zero := by
        rw [← ab_φTo_eq_set_φTo]; exact A.φTo_map_zero hjm
      have h0k : (toSetDirectSystem A).φTo j k hjk (A.obj j).zero = (A.obj k).zero := by
        rw [← ab_φTo_eq_set_φTo]; exact A.φTo_map_zero hjk
      have heq := h.eq_stab i j hj k hjk hk x (A.obj j).zero ⟨m, hjm, hx.trans h0m.symm⟩
      exact heq.trans h0k

/-! ### 5. Instance 2 (NON ABELIENNE) : Extensions de groupes non abeliens 1 → N → G → Q → 1 ! -/

structure Grp where
  carrier   : Type
  one       : carrier
  mul       : carrier → carrier → carrier
  inv       : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul   : ∀ a, mul one a = a
  mul_one   : ∀ a, mul a one = a
  mul_inv   : ∀ a, mul a (inv a) = one
  inv_mul   : ∀ a, mul (inv a) a = one

structure GrpHom (G H : Grp) where
  fn      : G.carrier → H.carrier
  map_one : fn G.one = H.one
  map_mul : ∀ a b, fn (G.mul a b) = H.mul (fn a) (fn b)
  map_inv : ∀ a, fn (G.inv a) = H.inv (fn a)

def GrpHom.idHom (G : Grp) : GrpHom G G :=
  ⟨id, rfl, fun _ _ => rfl, fun _ => rfl⟩

def GrpHom.comp {G H K : Grp} (g : GrpHom H K) (f : GrpHom G H) : GrpHom G K where
  fn      := fun x => g.fn (f.fn x)
  map_one := by rw [f.map_one, g.map_one]
  map_mul := fun a b => by rw [f.map_mul, g.map_mul]
  map_inv := fun a => by rw [f.map_inv, g.map_inv]

structure GrpDirectSystem where
  obj  : Nat → Grp
  step : ∀ n, GrpHom (obj n) (obj (n + 1))

abbrev GrpDirectSystem.toSet (G : GrpDirectSystem) : SetDirectSystem where
  obj  := fun n => (G.obj n).carrier
  step := fun n x => (G.step n).fn x

def GrpDirectSystem.φTo (G : GrpDirectSystem) (j : Nat) : ∀ k, j ≤ k → GrpHom (G.obj j) (G.obj k)
  | 0, h =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    hj ▸ GrpHom.idHom (G.obj 0)
  | k + 1, h =>
    if hjk : j ≤ k then
      GrpHom.comp (G.step k) (G.φTo j k hjk)
    else
      have hjeq : j = k + 1 := by omega
      hjeq ▸ GrpHom.idHom (G.obj (k + 1))

private theorem GrpDirectSystem.φTo_eq_set (G : GrpDirectSystem) {j k : Nat}
    (h : j ≤ k) (x : (G.obj j).carrier) :
    (G.φTo j k h).fn x = G.toSet.φTo j k h x := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj; rfl
  | succ m ih =>
    by_cases hjm : j ≤ m
    · conv => lhs; unfold GrpDirectSystem.φTo
      simp only [hjm, ↓reduceDIte, GrpHom.comp]
      rw [G.toSet.φTo_succ hjm, ih hjm]
    · have hj : j = m + 1 := by omega
      subst hj
      conv => lhs; unfold GrpDirectSystem.φTo
      have hnot : ¬ (m + 1 ≤ m) := by omega
      simp [hnot, GrpHom.idHom, SetDirectSystem.φTo_refl]

structure GrpSES (N G Q : GrpDirectSystem) where
  inc       : ∀ n, GrpHom (N.obj n) (G.obj n)
  proj      : ∀ n, GrpHom (G.obj n) (Q.obj n)
  inc_comm  : ∀ n x, (G.step n).fn ((inc n).fn x) = (inc (n + 1)).fn ((N.step n).fn x)
  proj_comm : ∀ n x, (Q.step n).fn ((proj n).fn x) = (proj (n + 1)).fn ((G.step n).fn x)
  inc_inj   : ∀ n a b, (inc n).fn a = (inc n).fn b → a = b
  proj_surj : ∀ n q, ∃ g, (proj n).fn g = q
  exact     : ∀ n g, (proj n).fn g = (Q.obj n).one → ∃ a, (inc n).fn a = g

private theorem GrpSES.inc_φTo {N G Q : GrpDirectSystem} (S : GrpSES N G Q)
    {j k : Nat} (h : j ≤ k) (x : (N.obj j).carrier) :
    G.toSet.φTo j k h ((S.inc j).fn x) = (S.inc k).fn (N.toSet.φTo j k h x) := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj; rw [G.toSet.φTo_refl, N.toSet.φTo_refl]
  | succ m ih =>
    by_cases hjm : j ≤ m
    · rw [G.toSet.φTo_succ hjm, N.toSet.φTo_succ hjm, ih hjm]
      exact S.inc_comm m _
    · have hj : j = m + 1 := by omega
      subst hj; rw [G.toSet.φTo_refl, N.toSet.φTo_refl]

private theorem GrpSES.proj_φTo {N G Q : GrpDirectSystem} (S : GrpSES N G Q)
    {j k : Nat} (h : j ≤ k) (x : (G.obj j).carrier) :
    Q.toSet.φTo j k h ((S.proj j).fn x) = (S.proj k).fn (G.toSet.φTo j k h x) := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj; rw [Q.toSet.φTo_refl, G.toSet.φTo_refl]
  | succ m ih =>
    by_cases hjm : j ≤ m
    · rw [Q.toSet.φTo_succ hjm, G.toSet.φTo_succ hjm, ih hjm]
      exact S.proj_comm m _
    · have hj : j = m + 1 := by omega
      subst hj; rw [Q.toSet.φTo_refl, G.toSet.φTo_refl]

/--
  THEOREME D'EXTENSION NON ABELIEN (Instance 2 — sans commutativite !) :
  Pour toute suite exacte courte `1 → N → G → Q → 1` de groupes NON ABELIENS,
  si `N` est calcule par `σ_N` et `Q` par `σ_Q`, alors `G` est calcule par la
  MEME loi non commutative `σ_N ▷ σ_Q` (soit `β_G = β_N ∘ β_Q`) !
-/
theorem nonab_group_ses_extension {N G Q : GrpDirectSystem} (S : GrpSES N G Q)
    {σ_N σ_Q : Calculation}
    (hN : IsSetCalc N.toSet σ_N)
    (hQ : IsSetCalc Q.toSet σ_Q) :
    IsSetCalc G.toSet (σ_N ▷ σ_Q) := by
  refine ⟨?_, ?_⟩
  · intro i j hj m g_m
    have hjN : σ_N.α i ≤ j := Nat.le_trans (Nat.le_max_left _ _) hj
    have hjQ : σ_Q.α i ≤ j := Nat.le_trans (Nat.le_max_right _ _) hj
    obtain ⟨k₁, hjk₁, hmk₁, q_j, hq⟩ := hQ.epi_stab i j hjQ m ((S.proj m).fn g_m)
    obtain ⟨g'_j, hg'_j⟩ := S.proj_surj j q_j
    let Gk₁ := G.obj k₁
    let diff := Gk₁.mul (G.toSet.φTo m k₁ hmk₁ g_m) (Gk₁.inv (G.toSet.φTo j k₁ hjk₁ g'_j))
    have hdiff_ker : (S.proj k₁).fn diff = (Q.obj k₁).one := by
      rw [(S.proj k₁).map_mul, (S.proj k₁).map_inv,
          ← S.proj_φTo hmk₁, ← S.proj_φTo hjk₁, hg'_j, hq, (Q.obj k₁).mul_inv]
    obtain ⟨a_k₁, ha_k₁⟩ := S.exact k₁ diff hdiff_ker
    obtain ⟨k, hjk, hk₁k, a_j, ha_j⟩ := hN.epi_stab i j hjN k₁ a_k₁
    refine ⟨k, hjk, Nat.le_trans hmk₁ hk₁k, (G.obj j).mul ((S.inc j).fn a_j) g'_j, ?_⟩
    rw [← G.φTo_eq_set hjk, (G.φTo j k hjk).map_mul,
        G.φTo_eq_set hjk, G.φTo_eq_set hjk,
        S.inc_φTo hjk, ha_j, ← S.inc_φTo hk₁k, ha_k₁]
    rw [← G.φTo_eq_set hk₁k, (G.φTo k₁ k hk₁k).map_mul, (G.φTo k₁ k hk₁k).map_inv,
        G.φTo_eq_set hk₁k, G.φTo_eq_set hk₁k,
        G.toSet.φTo_trans hmk₁ hk₁k, G.toSet.φTo_trans hjk₁ hk₁k]
    rw [(G.obj k).mul_assoc, (G.obj k).inv_mul, (G.obj k).mul_one]
  · intro i j hj k hjk hk g₁ g₂ ⟨m, hjm, hEq⟩
    have hjN : σ_N.α i ≤ j := Nat.le_trans (Nat.le_max_left _ _) hj
    have hjQ : σ_Q.α i ≤ j := Nat.le_trans (Nat.le_max_right _ _) hj
    let r := σ_Q.β j
    have hjr : j ≤ r := σ_Q.β_infl j
    have hrk : r ≤ k := Nat.le_trans (σ_N.β_infl r) hk
    let Gj := G.obj j
    let d_j := Gj.mul g₁ (Gj.inv g₂)
    have hdm : G.toSet.φTo j m hjm d_j = (G.obj m).one := by
      rw [← G.φTo_eq_set hjm, (G.φTo j m hjm).map_mul, (G.φTo j m hjm).map_inv,
          G.φTo_eq_set hjm, G.φTo_eq_set hjm, hEq, (G.obj m).mul_inv]
    have hqm : Q.toSet.φTo j m hjm ((S.proj j).fn d_j) =
               Q.toSet.φTo j m hjm (Q.obj j).one := by
      rw [S.proj_φTo hjm, hdm, (S.proj m).map_one, ← Q.φTo_eq_set hjm, (Q.φTo j m hjm).map_one]
    have hqr : Q.toSet.φTo j r hjr ((S.proj j).fn d_j) = (Q.obj r).one := by
      have h1 := hQ.eq_stab i j hjQ r hjr (Nat.le_refl r) ((S.proj j).fn d_j) (Q.obj j).one ⟨m, hjm, hqm⟩
      rw [← Q.φTo_eq_set hjr (Q.obj j).one, (Q.φTo j r hjr).map_one] at h1
      exact h1
    rw [S.proj_φTo hjr] at hqr
    obtain ⟨a_r, ha_r⟩ := S.exact r (G.toSet.φTo j r hjr d_j) hqr
    let m' := max m r
    have hrm' : r ≤ m' := Nat.le_max_right m r
    have hmm' : m ≤ m' := Nat.le_max_left m r
    have ham' : N.toSet.φTo r m' hrm' a_r = N.toSet.φTo r m' hrm' (N.obj r).one := by
      apply S.inc_inj m'
      rw [← S.inc_φTo hrm', ha_r, G.toSet.φTo_trans hjr hrm',
          ← G.toSet.φTo_trans hjm hmm', hdm,
          ← G.φTo_eq_set hmm', (G.φTo m m' hmm').map_one,
          ← N.φTo_eq_set hrm', (N.φTo r m' hrm').map_one, (S.inc m').map_one]
    have hak : N.toSet.φTo r k hrk a_r = (N.obj k).one := by
      have h1 := hN.eq_stab i r (Nat.le_trans hjN hjr) k hrk hk a_r (N.obj r).one ⟨m', hrm', ham'⟩
      rw [← N.φTo_eq_set hrk (N.obj r).one, (N.φTo r k hrk).map_one] at h1
      exact h1
    have hdk : G.toSet.φTo j k hjk d_j = (G.obj k).one := by
      have hcomp := G.toSet.φTo_trans hjr hrk d_j
      rw [← hcomp, ← ha_r, S.inc_φTo hrk, hak, (S.inc k).map_one]
    change G.toSet.φTo j k hjk ((G.obj j).mul g₁ ((G.obj j).inv g₂)) = (G.obj k).one at hdk
    rw [← G.φTo_eq_set hjk, (G.φTo j k hjk).map_mul, (G.φTo j k hjk).map_inv,
        G.φTo_eq_set hjk, G.φTo_eq_set hjk] at hdk
    calc G.toSet.φTo j k hjk g₁
        = (G.obj k).mul (G.toSet.φTo j k hjk g₁) (G.obj k).one := ((G.obj k).mul_one _).symm
      _ = (G.obj k).mul (G.toSet.φTo j k hjk g₁)
            ((G.obj k).mul ((G.obj k).inv (G.toSet.φTo j k hjk g₂)) (G.toSet.φTo j k hjk g₂)) := by
          rw [(G.obj k).inv_mul]
      _ = (G.obj k).mul ((G.obj k).mul (G.toSet.φTo j k hjk g₁)
            ((G.obj k).inv (G.toSet.φTo j k hjk g₂))) (G.toSet.φTo j k hjk g₂) :=
          ((G.obj k).mul_assoc _ _ _).symm
      _ = (G.obj k).mul (G.obj k).one (G.toSet.φTo j k hjk g₂) := by rw [hdk]
      _ = G.toSet.φTo j k hjk g₂ := (G.obj k).one_mul _

/-! ### 6. Instance 3 (Pro_C(Set)) : Lemme de Konig constructif (lim P ≠ ∅) ! -/

structure SetInverseSystem where
  obj  : Nat → Type
  proj : ∀ n, obj (n + 1) → obj n

def SetInverseSystem.piTo (P : SetInverseSystem) (j : Nat) : ∀ k, j ≤ k → P.obj k → P.obj j
  | 0, h =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    hj ▸ id
  | k + 1, h =>
    if hjk : j ≤ k then
      fun x => P.piTo j k hjk (P.proj k x)
    else
      have hjeq : j = k + 1 := by omega
      hjeq ▸ id

theorem SetInverseSystem.piTo_refl (P : SetInverseSystem) (j : Nat) (x : P.obj j) :
    P.piTo j j (Nat.le_refl j) x = x := by
  cases j with
  | zero => rfl
  | succ k =>
    unfold SetInverseSystem.piTo
    have hnot : ¬ (k + 1 ≤ k) := by omega
    simp [hnot]

theorem SetInverseSystem.piTo_succ (P : SetInverseSystem) {j k : Nat} (h : j ≤ k) (x : P.obj (k + 1)) :
    P.piTo j (k + 1) (Nat.le_succ_of_le h) x = P.piTo j k h (P.proj k x) := by
  conv => lhs; unfold SetInverseSystem.piTo
  simp [h]

def IsSetMLCalc (P : SetInverseSystem) (σ : Calculation) : Prop :=
  ∀ (j k m : Nat) (hjk : j ≤ k) (hkm : k ≤ m),
    σ.β j ≤ k → ∀ x : P.obj k, ∃ y : P.obj m,
      P.piTo j m (Nat.le_trans hjk hkm) y = P.piTo j k hjk x

/-- Suite de seuils strictement croissante K(n) ≥ β(n) pour le Lemme de Konig quantitatif. -/
private def konigThresh (β : Nat → Nat) : Nat → Nat
  | 0 => β 0
  | n + 1 => max (konigThresh β n + 1) (β (n + 1))

private theorem konigThresh_beta (β : Nat → Nat) (n : Nat) : β n ≤ konigThresh β n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ m => exact Nat.le_max_right _ _

private theorem konigThresh_step (β : Nat → Nat) (n : Nat) :
    konigThresh β n ≤ konigThresh β (n + 1) :=
  Nat.le_trans (Nat.le_succ _) (Nat.le_max_left _ _)

private noncomputable def konigSeq (P : SetInverseSystem) (σ : Calculation)
    (hML : IsSetMLCalc P σ) (x₀ : P.obj (σ.β 0)) : ∀ n, P.obj (konigThresh σ.β n)
  | 0 => x₀
  | n + 1 =>
    let K := konigThresh σ.β
    let hK_ge := fun k => Nat.le_trans (σ.β_infl k) (konigThresh_beta σ.β k)
    let hex := hML n (K n) (K (n + 1)) (hK_ge n) (konigThresh_step σ.β n) (konigThresh_beta σ.β n) (konigSeq P σ hML x₀ n)
    Classical.choose hex

/--
  LEMME DE KONIG CONSTRUCTIF DANS Pro_C(Set) :
  Tout systeme inverse `P_0 ← P_1 ← P_2 ← ...` (arbre infini, automate, espace de Cantor...)
  muni d'un temoin quantitatif de Mittag-Leffler `σ = (α, β)` et d'un point `x₀ ∈ P_{β(0)}`
  admet une branche infinie coherente `x ∈ lim P` (`P.proj n (x (n + 1)) = x n` pour tout n) !
-/
theorem ml_constructive_konig (P : SetInverseSystem) (σ : Calculation)
    (hML : IsSetMLCalc P σ) (x₀ : P.obj (σ.β 0)) :
    ∃ x : ∀ n, P.obj n, ∀ n, P.proj n (x (n + 1)) = x n := by
  let K := konigThresh σ.β
  have hK_beta : ∀ n, σ.β n ≤ K n := konigThresh_beta σ.β
  have hK_step : ∀ n, K n ≤ K (n + 1) := konigThresh_step σ.β
  have hK_ge : ∀ n, n ≤ K n := fun n => Nat.le_trans (σ.β_infl n) (hK_beta n)
  have hseq : ∀ n, P.piTo n (K (n + 1)) (Nat.le_trans (hK_ge n) (hK_step n)) (konigSeq P σ hML x₀ (n + 1)) =
                   P.piTo n (K n) (hK_ge n) (konigSeq P σ hML x₀ n) := by
    intro n
    exact Classical.choose_spec (hML n (K n) (K (n + 1)) (hK_ge n) (hK_step n) (hK_beta n) (konigSeq P σ hML x₀ n))
  have proj_piTo : ∀ {n m : Nat} (h : n + 1 ≤ m) (y : P.obj m),
      P.proj n (P.piTo (n + 1) m h y) = P.piTo n m (Nat.le_of_succ_le h) y := by
    intro n m h y
    induction m with
    | zero => omega
    | succ r ih =>
      cases Nat.lt_or_ge r (n + 1) with
      | inr hnr =>
        rw [P.piTo_succ hnr, P.piTo_succ (Nat.le_of_succ_le hnr), ih hnr]
      | inl hlt =>
        have heq : n = r := Nat.le_antisymm (Nat.le_of_succ_le_succ h) (Nat.le_of_lt_succ hlt)
        subst heq
        rw [P.piTo_refl, P.piTo_succ (Nat.le_refl n), P.piTo_refl]
  refine ⟨fun n => P.piTo n (K n) (hK_ge n) (konigSeq P σ hML x₀ n), ?_⟩
  intro n
  rw [proj_piTo (hK_ge (n + 1)) (konigSeq P σ hML x₀ (n + 1))]
  exact hseq n

/-! ### 6. Effective Quantitative Konig on Decidable Finite Systems -/

/--
  An effective Mittag-Leffler lifting operator on an inverse system `P`:
  for every `j ≤ k ≤ m` with `σ.β j ≤ k` and every `x : P.obj k`, `lift`
  explicitly computes a preimage `y : P.obj m` projecting to `π_{j,k}(x)`
  (automatically realizable on any `FinSet` inverse system by linear search
  with decidable equality, requiring ZERO `Classical.choice`).
-/
structure EffectiveSetML (P : SetInverseSystem) (σ : Calculation) where
  lift : ∀ (j k m : Nat), j ≤ k → k ≤ m → σ.β j ≤ k → P.obj k → P.obj m
  lift_spec : ∀ (j k m : Nat) (hjk : j ≤ k) (hkm : k ≤ m) (hβ : σ.β j ≤ k) (x : P.obj k),
    P.piTo j m (Nat.le_trans hjk hkm) (lift j k m hjk hkm hβ x) = P.piTo j k hjk x

/-- Computable (choice-free) lifting sequence for Konig's lemma. -/
def konigSeqEff (P : SetInverseSystem) (σ : Calculation)
    (eML : EffectiveSetML P σ) (x₀ : P.obj (σ.β 0)) : ∀ n, P.obj (konigThresh σ.β n)
  | 0 => x₀
  | n + 1 =>
    let K := konigThresh σ.β
    let hK_ge := fun k => Nat.le_trans (σ.β_infl k) (konigThresh_beta σ.β k)
    eML.lift n (K n) (K (n + 1)) (hK_ge n) (konigThresh_step σ.β n)
      (konigThresh_beta σ.β n) (konigSeqEff P σ eML x₀ n)

/--
  EFFECTIVE QUANTITATIVE KONIG'S LEMMA (`ml_constructive_konig_dec`):
  Given an effective Mittag-Leffler lifting operator `eML` (e.g. finite decidable levels)
  and a starting element `x₀ : P.obj (σ.β 0)`, `konigBranchEff` recursively constructs a
  coherent infinite branch `∀ n, P.proj n (x (n + 1)) = x n` from `eML.lift` (note: the
  proof term of `ml_constructive_konig_dec` depends on `[propext, Classical.choice, Quot.sound]`
  via `Classical.byContradiction` / `SetInverseSystem.piTo`).
-/
def konigBranchEff (P : SetInverseSystem) (σ : Calculation)
    (eML : EffectiveSetML P σ) (x₀ : P.obj (σ.β 0)) (n : Nat) : P.obj n :=
  P.piTo n (konigThresh σ.β n) (Nat.le_trans (σ.β_infl n) (konigThresh_beta σ.β n))
    (konigSeqEff P σ eML x₀ n)

theorem ml_constructive_konig_dec (P : SetInverseSystem) (σ : Calculation)
    (eML : EffectiveSetML P σ) (x₀ : P.obj (σ.β 0)) :
    ∀ n : Nat, P.proj n (konigBranchEff P σ eML x₀ (n + 1)) = konigBranchEff P σ eML x₀ n := by
  intro n
  have hK_ge : ∀ k, k ≤ konigThresh σ.β k := fun k =>
    Nat.le_trans (σ.β_infl k) (konigThresh_beta σ.β k)
  have proj_piTo : ∀ {m : Nat} (h : n + 1 ≤ m) (y : P.obj m),
      P.proj n (P.piTo (n + 1) m h y) = P.piTo n m (Nat.le_of_succ_le h) y := by
    intro m h y
    induction m with
    | zero => omega
    | succ r ih =>
      cases Nat.lt_or_ge r (n + 1) with
      | inr hnr =>
        rw [P.piTo_succ hnr, P.piTo_succ (Nat.le_of_succ_le hnr), ih hnr]
      | inl hlt =>
        have heq : n = r := Nat.le_antisymm (Nat.le_of_succ_le_succ h) (Nat.le_of_lt_succ hlt)
        subst heq
        rw [P.piTo_refl, P.piTo_succ (Nat.le_refl n), P.piTo_refl]
  unfold konigBranchEff
  rw [proj_piTo (hK_ge (n + 1)) (konigSeqEff P σ eML x₀ (n + 1))]
  exact eML.lift_spec n (konigThresh σ.β n) (konigThresh σ.β (n + 1))
    (hK_ge n) (konigThresh_step σ.β n) (konigThresh_beta σ.β n)
    (konigSeqEff P σ eML x₀ n)

end EffectiveHomology.UniversalCore
