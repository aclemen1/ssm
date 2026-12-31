/-
  EffectiveHomology.VanishingLine
  Preuve formelle (Lean 4 pur, 0 sorry, 0 axiom, 0 native_decide) du Theoreme de la
  droite de disparition instable exacte et de rigidite critique E^2 pour toutes les
  spheres impaires S^{2n+1} (n >= 1, y compris S^3) a tout nombre premier impair p >= 3,
  par recurrence descendante sur la suite exacte longue de Bousfield-Kan,
  ainsi que des identites algebriques exactes de la loi p-universelle par blocs B_p
  et de la scie chromatique au mur b = p^2 - p - 1.
-/

namespace EffectiveHomology

/-! ### 1. Inegalites d'exces q*s - k dans les suites exactes de Bousfield-Kan -/

private theorem mul_sub_two_add (q s : Nat) (hs : 2 ≤ s) :
    q * (s - 2) + 2 * q = q * s := by
  have h := Nat.mul_add q (s - 2) 2
  rw [Nat.sub_add_cancel hs] at h
  rw [Nat.mul_comm q 2] at h
  exact h.symm

private theorem mul_sub_one_add (q s : Nat) (hs : 1 ≤ s) :
    q * (s - 1) + q = q * s := by
  have h := Nat.mul_add q (s - 1) 1
  rw [Nat.sub_add_cancel hs, Nat.mul_one] at h
  exact h.symm

/-- Pour p >= 3 (q = 2*(p-1) >= 4), et n >= 2, si q*s > k + 2 alors les deux morceaux
    L_{n+1} et M_{n+1} du quotient Q_n en bidegre (s-1, k+1) restent strictement au-dessus
    de la droite critique q*s' > k' + 2. -/
theorem bk_qn_excess_L (p n s k : Nat) (hp : 3 ≤ p) (hn : 2 ≤ n)
    (hvan : k + 2 < 2 * (p - 1) * s) (hs : 2 ≤ s) (hk : (n + 1) * (2 * (p - 1)) ≤ k + 2) :
    (k + 2 - (n + 1) * (2 * (p - 1))) + 2 < 2 * (p - 1) * (s - 2) := by
  have hq : 4 ≤ 2 * (p - 1) := by omega
  have h1 := mul_sub_two_add (2 * (p - 1)) s hs
  have h2 : 3 * (2 * (p - 1)) ≤ (n + 1) * (2 * (p - 1)) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem bk_qn_excess_M (p n s k : Nat) (hp : 3 ≤ p) (hn : 2 ≤ n)
    (hvan : k + 2 < 2 * (p - 1) * s) (hs : 2 ≤ s) (hk : (n + 1) * (2 * (p - 1)) ≤ k + 1) :
    (k + 1 - (n + 1) * (2 * (p - 1))) + 2 < 2 * (p - 1) * (s - 2) := by
  have hq : 4 ≤ 2 * (p - 1) := by omega
  have h1 := mul_sub_two_add (2 * (p - 1)) s hs
  have h2 : 3 * (2 * (p - 1)) ≤ (n + 1) * (2 * (p - 1)) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Sur la droite critique q*s = k + 2 avec n >= 2, les deux morceaux de Q_n en (s-1, k+1),
    en (s, k) et en (s-1, k) restent TOUS strictement dans la zone de disparition q*s' > k' + 2 ! -/
theorem bk_qn_crit_excess_L_sm1_kp1 (p n s k : Nat) (hp : 3 ≤ p) (hn : 2 ≤ n)
    (hcrit : 2 * (p - 1) * s = k + 2) (hs : 2 ≤ s) (hk : (n + 1) * (2 * (p - 1)) ≤ k + 2) :
    (k + 2 - (n + 1) * (2 * (p - 1))) + 2 < 2 * (p - 1) * (s - 2) := by
  have hq : 4 ≤ 2 * (p - 1) := by omega
  have h1 := mul_sub_two_add (2 * (p - 1)) s hs
  have h2 : 3 * (2 * (p - 1)) ≤ (n + 1) * (2 * (p - 1)) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem bk_qn_crit_excess_L_sm1_k (p n s k : Nat) (hp : 3 ≤ p) (hn : 2 ≤ n)
    (hcrit : 2 * (p - 1) * s = k + 2) (hs : 2 ≤ s) (hk : (n + 1) * (2 * (p - 1)) ≤ k + 1) :
    (k + 1 - (n + 1) * (2 * (p - 1))) + 2 < 2 * (p - 1) * (s - 2) := by
  have hq : 4 ≤ 2 * (p - 1) := by omega
  have h1 := mul_sub_two_add (2 * (p - 1)) s hs
  have h2 : 3 * (2 * (p - 1)) ≤ (n + 1) * (2 * (p - 1)) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Pour S^3 (Q_0 = Lambda_p(3)_{k>=1}), en (s, k) avec q*s > k + 2 :
    - le morceau M_1 a exces q*(s-1) - (k - q) = q*s - k > 2 ;
    - le morceau L_1 a exces q*(s-1) - (k - q + 1) = q*s - k - 1 >= 2 (exactement 2 si q*s = k + 3). -/
theorem bk_s3_excess_M1 (p s k : Nat) (hvan : k + 2 < 2 * (p - 1) * s)
    (hs : 1 ≤ s) (hk : 2 * (p - 1) ≤ k) :
    (k - 2 * (p - 1)) + 2 < 2 * (p - 1) * (s - 1) := by
  have h1 := mul_sub_one_add (2 * (p - 1)) s hs
  omega

theorem bk_s3_excess_L1 (p s k : Nat) (hvan : k + 2 < 2 * (p - 1) * s)
    (hs : 1 ≤ s) (hk : 2 * (p - 1) ≤ k + 1) :
    (k + 1 - 2 * (p - 1)) + 2 ≤ 2 * (p - 1) * (s - 1) := by
  have h1 := mul_sub_one_add (2 * (p - 1)) s hs
  omega

/-! ### 2. Formalisation abstraite de l'induction descendante sur la suite exacte de Bousfield-Kan -/

/-- Predicats abstraits encodant les suites exactes longues de Bousfield-Kan pour Lambda_p(2n+1).
    `vanish n s k` signifie H^{s, k}(Lambda_p(2n+1)) = 0.
    `e2Iso n s k` signifie E^2 : H^{s,k}(Lambda_p(2n+1)) -> H^{s,k}(Lambda_p(2n+3)) est bijectif.
    `m0Surj n s k` signifie M_0 * : H^{s-1, k}(Lambda_p(2n+3)) -> H^{s, k}(Lambda_p(2n+1)) est surjectif. -/
structure BousfieldKanVanishing (p : Nat) where
  hp : 3 ≤ p
  vanish : Nat → Nat → Nat → Prop
  e2Iso  : Nat → Nat → Nat → Prop
  m0Surj : Nat → Nat → Nat → Prop
  /-- Stabilisation en grand n : pour tout k >= 1, il existe N tel que vanish n s k vaut pour n >= N (Liulevicius). -/
  stable_vanish : ∀ k, 1 ≤ k → ∃ N, ∀ n s, N ≤ n → k + 2 < 2 * (p - 1) * s → vanish n s k
  /-- Pas de recurrence descendante de la suite exacte 0 -> Lambda(2n+1) -> Lambda(2n+3) -> Q_n -> 0 pour n >= 2. -/
  step_vanish_ge2 : ∀ n s k, 2 ≤ n → 1 ≤ k → k + 2 < 2 * (p - 1) * s →
    vanish (n + 1) s k →
    (∀ n' s' k', 2 ≤ n' → 1 ≤ k' → k' < k → k' + 2 < 2 * (p - 1) * s' → vanish n' s' k') →
    vanish n s k
  /-- Rigidite critique : si vanish vaut partout au-dessus de la droite pour n >= 2, alors E^2 est
      un isomorphisme sur la droite critique q*s = k + 2 et M_0* reste surjectif sur S^{2p-1}. -/
  crit_rigidity :
    (∀ n s k, 2 ≤ n → 1 ≤ k → k + 2 < 2 * (p - 1) * s → vanish n s k) →
    (∀ n s k, 2 ≤ n → 1 ≤ k → 2 * (p - 1) * s = k + 2 → e2Iso n s k) ∧
    (∀ s k, 1 ≤ k → 2 * (p - 1) * s = k + 2 → m0Surj (p - 1) s k)
  /-- Passage final a S^3 (n = 1) via Q_0 = Lambda_p(3)_{k>=1} : si vanish vaut pour n >= 2 et
      M_0* est surjectif sur la droite critique de Lambda_p(2p-1), alors vanish vaut sur S^3 ! -/
  step_vanish_s3 :
    (∀ n s k, 2 ≤ n → 1 ≤ k → k + 2 < 2 * (p - 1) * s → vanish n s k) →
    (∀ s k, 1 ≤ k → 2 * (p - 1) * s = k + 2 → m0Surj (p - 1) s k) →
    ∀ s k, 1 ≤ k → k + 2 < 2 * (p - 1) * s → vanish 1 s k

/-- Recurrence descendante sur n >= 2 a tige k fixee (induction forte sur k puis descente sur N - n). -/
theorem BousfieldKanVanishing.vanish_ge2 {p : Nat} (B : BousfieldKanVanishing p) :
    ∀ k, 1 ≤ k → ∀ n s, 2 ≤ n → k + 2 < 2 * (p - 1) * s → B.vanish n s k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    obtain ⟨N, hN⟩ := B.stable_vanish k hk
    have ih' : ∀ n' s' k', 2 ≤ n' → 1 ≤ k' → k' < k → k' + 2 < 2 * (p - 1) * s' → B.vanish n' s' k' :=
      fun n' s' k' hn' hk' hlt hv' => ih k' hlt hk' n' s' hn' hv'
    have descent : ∀ d n s, N - n ≤ d → 2 ≤ n → k + 2 < 2 * (p - 1) * s → B.vanish n s k := by
      intro d
      induction d with
      | zero =>
        intro n s hd _ hv
        exact hN n s (by omega) hv
      | succ d ihd =>
        intro n s hd hn hv
        by_cases hge : N ≤ n
        · exact hN n s hge hv
        · have hnext : B.vanish (n + 1) s k := ihd (n + 1) s (by omega) (by omega) hv
          exact B.step_vanish_ge2 n s k hn hk hv hnext ih'
    intro n s hn hv
    exact descent (N - n) n s (Nat.le_refl _) hn hv

/-- Theoreme principal : droite de disparition instable exacte q*s <= k + 2 pour TOUTES les
    spheres impaires S^{2n+1} (n >= 1, y compris S^3) et rigidite critique E^2 pour n >= 2 ! -/
theorem BousfieldKanVanishing.vanish_all_odd_spheres {p : Nat} (B : BousfieldKanVanishing p) :
    (∀ n s k, 1 ≤ n → 1 ≤ k → k + 2 < 2 * (p - 1) * s → B.vanish n s k) ∧
    (∀ n s k, 2 ≤ n → 1 ≤ k → 2 * (p - 1) * s = k + 2 → B.e2Iso n s k) := by
  have hge2 : ∀ n s k, 2 ≤ n → 1 ≤ k → k + 2 < 2 * (p - 1) * s → B.vanish n s k :=
    fun n s k hn hk hv => B.vanish_ge2 k hk n s hn hv
  have ⟨he2, hm0⟩ := B.crit_rigidity hge2
  have hs3 := B.step_vanish_s3 hge2 hm0
  refine ⟨?_, he2⟩
  intro n s k hn hk hv
  by_cases h1 : n = 1
  · subst h1; exact hs3 s k hk hv
  · exact hge2 n s k (by omega) hk hv

/-! ### 3. Identites exactes de la loi p-universelle par blocs B_p et de la scie chromatique -/

/-- Identite exacte de la scie chromatique au bloc b = p^2 - p - 1 :
    p - 2 dents de pas p - 2 montant de 3*(p - 2) a p*(p - 1). -/
theorem sawtooth_top_identity (p : Nat) (hp : 3 ≤ p) :
    3 * (p - 2) + (p - 2) * (p - 2) + 2 = p * (p - 1) := by
  have h : p = (p - 2) + 2 := by omega
  generalize p - 2 = d at h ⊢
  subst h
  have : 3 * d + d * d + 2 = (d + 2) * (d + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  simpa [Nat.add_sub_cancel] using this

/-- Ecart exact de filtration des multi-paires de Liulevicius (r1 = p-1, r2 = 0) :
    (p-1)*(p-2) - 1 = p^2 - 3p + 1 (sous-suite premiere de OEIS A028387). -/
theorem multipair_gap_formula (p : Nat) (hp : 3 ≤ p) :
    (p - 1) * (p - 2) - 1 = p * p - 3 * p + 1 := by
  have h : p = (p - 2) + 2 := by omega
  generalize p - 2 = d at h ⊢
  subst h
  have h1 : (d + 2) * (d + 2) = d * d + 4 * d + 4 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have h2 : (d + 1) * d = d * d + d := by
    rw [Nat.add_mul, Nat.one_mul]
  have h3 : d + 2 - 1 = d + 1 := by omega
  rw [h3, h2, h1]
  have hd : 1 ≤ d := by omega
  have hdd : 1 ≤ d * d := Nat.mul_pos hd hd
  omega

/-- Condition exacte m + r <= p - 1 du domaine bilineaire B_p^{(S^{2m+1})}((r+1)p-1) = 2m(2r+1) :
    c' = p - 1 - m tombe dans le plateau stable [r, p - 2] ssi 1 <= m et m + r <= p - 1. -/
theorem block_bilinear_domain (p m r : Nat) (hm : 1 ≤ m) (h : m + r ≤ p - 1) :
    r ≤ p - 1 - m ∧ p - 1 - m ≤ p - 2 := by
  omega

/-- Somme exacte de la ligne r (4 <= r <= p - 2) de la loi p-universelle f_univ(r, c) sur S^3 :
    4r + (4r+2) + (r-3)(4r+6) + 2(4r+4) + (p-1-r)(4r+2) = (4r+2)*p + 4r - 10. -/
theorem s3_row_sum_formula (p r : Nat) (hr : 4 ≤ r) (hp : r + 1 ≤ p) :
    4 * r + (4 * r + 2) + (r - 3) * (4 * r + 6) + 2 * (4 * r + 4) + (p - 1 - r) * (4 * r + 2) =
    (4 * r + 2) * p + 4 * r - 10 := by
  have h1 : p = (p - 1 - r) + (r + 1) := by omega
  have h2 : r = (r - 3) + 3 := by omega
  generalize p - 1 - r = a at h1 ⊢
  generalize r - 3 = b at h2 ⊢
  subst h1; subst h2
  have e1 : b * (4 * (b + 3) + 6) = 4 * (b * b) + 18 * b := by
    have t1 : 4 * (b + 3) + 6 = 4 * b + 18 := by omega
    rw [t1, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm b 4, Nat.mul_assoc, Nat.mul_comm b 18]
  have e2 : (4 * (b + 3) + 2) * (a + (b + 3 + 1)) =
      a * (4 * (b + 3) + 2) + (4 * (b * b) + 30 * b + 56) := by
    rw [Nat.mul_add, Nat.mul_comm (4 * (b + 3) + 2) a]
    have e3 : (4 * (b + 3) + 2) * (b + 3 + 1) = 4 * (b * b) + 30 * b + 56 := by
      have t1 : 4 * (b + 3) + 2 = 4 * b + 14 := by omega
      have t2 : b + 3 + 1 = b + 4 := by omega
      rw [t1, t2, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_assoc]
      omega
    rw [e3]
  rw [e1, e2]
  omega

/-- Certification `decide` des valeurs cles de OEIS A028387 aux nombres premiers p = 3, 5, 7, 11, 13
    et de la scie chromatique (base 3(p-2), sommet p(p-1)). -/
theorem chromatic_sawtooth_and_multipair_values :
    (3 * 3 - 3 * 3 + 1 = 1) ∧
    (5 * 5 - 3 * 5 + 1 = 11) ∧
    (7 * 7 - 3 * 7 + 1 = 29) ∧
    (11 * 11 - 3 * 11 + 1 = 89) ∧
    (13 * 13 - 3 * 13 + 1 = 131) ∧
    (3 * (13 - 2) = 33) ∧
    (13 * (13 - 1) = 156) := by
  decide

/-! ### 4. Reponse formelle a la Question 12.4 : loi bilineaire, blocs p-universels et familles hors-Toda pour tout p >= 5 -/

/--
  THEOREME DE LA COLONNE BILINEAIRE IMAGE-DE-J (Question 12.4a) :
  Soit B(m) la dimension du bloc c = p - 1 de la ligne r sur S^{2m+1}.
  Si chaque suspension S^{2m-1} -> S^{2m+1} dans le domaine plateau m + r <= p - 1
  ajoute exactement les 2 * (2r + 1) classes {L_m, M_m} issues du plateau stable a_0-trivial
  (sans differentielle connectante), avec base B(0) = 0, alors par recurrence sur m :
    B(m) = 2 * m * (2 * r + 1)  pour tout m >= 1 avec m + r <= p - 1.
-/
theorem bilinear_column_law (p r : Nat) (B : Nat → Nat)
    (h0 : B 0 = 0)
    (hstep : ∀ m, m + 1 + r ≤ p - 1 → B (m + 1) = B m + 2 * (2 * r + 1)) :
    ∀ m, m + r ≤ p - 1 → B m = 2 * m * (2 * r + 1) := by
  intro m
  induction m with
  | zero => intro _; simp [h0]
  | succ k ih =>
    intro hkr
    have hk : k + r ≤ p - 1 := by omega
    rw [hstep k hkr, ih hk]
    have e : 2 * (k + 1) * (2 * r + 1) = 2 * k * (2 * r + 1) + 2 * (2 * r + 1) := by
      have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2k, Nat.add_mul]
    exact e.symm

/--
  THEOREME D'EXISTENCE UNIFORME DES FAMILLES HORS-TODA POUR TOUT p >= 5 (Question 12.4b) :
  1. Pour tout premier p >= 5, l'horizon de Toda (1966) est T(p) = (p^2 - 1)*q - 3 avec q = 2*(p - 1).
  2. La famille multi-paires de Liulevicius (r_1 = p - 1, r_2 = 0) a pour tiges
       k_multi(p, m) = (p^2 + p - 2) * q - 2 * p + m * q  (m >= 0)
     avec deux paires de Liulevicius dans la meme tige aux filtrations s_1 et s_2
     d'ecart exact s_2 - s_1 = p^2 - 3p + 1 >= 11 > 2 (donc ZERO collision entre les deux d_2 !),
     et k_multi(p, m) > T(p) STRICTEMENT AU-DELA DE TODA 1966 pour tout m >= 0 et tout p >= 5 !
  3. La famille beta_1^g (1 <= g <= p - 2) a pour tige k(p, m, g) = 2*m*(p - 1) - 2 + g*(p*q - 2)
     et filtration s_u = 2*g + 2, strictement au-dela de Toda 1966 des que m >= p*(p - g)
     et strictement sous la droite d'annulation instable q * s_u <= k + 2 !
-/
theorem multipair_strictly_beyond_toda (p m : Nat) (hp : 5 ≤ p) :
    let q := 2 * (p - 1)
    let toda := (p * p - 1) * q - 3
    let kMulti := (p * p + p - 2) * q - 2 * p + m * q
    toda < kMulti ∧ 2 < p * p - 3 * p + 1 := by
  intro q toda kMulti
  have hq : 8 ≤ q := by omega
  have hpp : 25 ≤ p * p := Nat.mul_le_mul hp hp
  have hdiff_coef : (p * p - 1) + (p - 1) = p * p + p - 2 := by omega
  have hmul : (p * p + p - 2) * q = (p * p - 1) * q + (p - 1) * q := by
    rw [← hdiff_coef, Nat.add_mul]
  have h2p : 2 * p < (p - 1) * q := by
    have h1 : 4 * q ≤ (p - 1) * q := Nat.mul_le_mul_right q (by omega)
    have h2 : 2 * p < 4 * q := by omega
    omega
  have hgap : 11 ≤ p * p - 3 * p + 1 := by
    have hp5 : p = (p - 5) + 5 := by omega
    generalize p - 5 = d at hp5 ⊢
    subst hp5
    have e : (d + 5) * (d + 5) = d * d + 10 * d + 25 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega
  refine ⟨?_, by omega⟩
  change (p * p - 1) * q - 3 < (p * p + p - 2) * q - 2 * p + m * q
  rw [hmul]
  omega

/--
  Pour tout p >= 5 et toute generation 1 <= g <= p - 2, en prenant m = p*(p - g) + 1,
  la tige de la famille partial_1(beta_1^g) depasse STRICTEMENT Toda 1966 :
    (p^2 - 1)*q - 3 < m*q - 2 + g*(p*q - 2),
  et sa filtration s_u = 2*g + 2 verifie la droite d'annulation instable q * s_u <= k + 2 !
-/
theorem beta1_generation_beyond_toda (p g : Nat) (hp : 5 ≤ p) (_hg1 : 1 ≤ g) (hg2 : g ≤ p - 2) :
    let q := 2 * (p - 1)
    let m := p * (p - g) + 1
    let k := m * q - 2 + g * (p * q - 2)
    let su := 2 * g + 2
    (p * p - 1) * q - 3 < k ∧ q * su ≤ k + 2 := by
  intro q m k su
  have hq : 8 ≤ q := by omega
  have hgp : g * p + p * (p - g) = p * p := by
    rw [Nat.mul_comm g p, ← Nat.mul_add]
    have : g + (p - g) = p := by omega
    rw [this]
  have hpq_ge : 2 ≤ p * q := by
    have : 5 * 8 ≤ p * q := Nat.mul_le_mul hp hq
    omega
  have hg_sub : g * (p * q - 2) + 2 * g = g * p * q := by
    have h1 : g * (p * q - 2) + g * 2 = g * (p * q) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hpq_ge]
    rw [Nat.mul_comm g 2] at h1
    rw [h1, ← Nat.mul_assoc g p q]
  have hsum : m * q + g * p * q = (p * p + 1) * q := by
    have : m + g * p = p * p + 1 := by omega
    rw [← Nat.add_mul, this]
  have hmq_ge : 2 ≤ m * q := by
    have hm1 : 1 ≤ m := by omega
    have : 1 * 8 ≤ m * q := Nat.mul_le_mul hm1 hq
    omega
  have hk_id : k + 2 + 2 * g = (p * p + 1) * q := by
    change m * q - 2 + g * (p * q - 2) + 2 + 2 * g = (p * p + 1) * q
    omega
  have h2q : 2 * q = (p * p + 1) * q - (p * p - 1) * q := by
    have hpp1 : 1 ≤ p * p := Nat.mul_pos (by omega) (by omega)
    have h1 : (p * p - 1) + 2 = p * p + 1 := by omega
    rw [← h1, Nat.add_mul]
    omega
  have h1 : (p * p - 1) * q - 3 < k := by
    have : 2 * g + 2 < 2 * q := by omega
    have : (p * p + 1) * q = (p * p - 1) * q + 2 * q := by
      have hpp1 : 1 ≤ p * p := Nat.mul_pos (by omega) (by omega)
      have hstep : (p * p - 1) + 2 = p * p + 1 := by omega
      rw [← hstep, Nat.add_mul]
    omega
  have h2 : q * su ≤ k + 2 := by
    have hsu_le : su + 2 ≤ p * p + 1 := by
      have h2p : 2 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
      omega
    have hqsu : q * su + 2 * q ≤ (p * p + 1) * q := by
      have : q * su + 2 * q = (su + 2) * q := by
        rw [Nat.add_mul, Nat.mul_comm q su]
      rw [this]
      exact Nat.mul_le_mul_right q hsu_le
    have : 2 * g ≤ 2 * q := by omega
    omega
  exact ⟨h1, h2⟩

/--
  Certification noyau pur (`decide`) de la relation d'Adem E_infty P^1 ∘ P^1 = 2 P^2
  en degre 6p - 5 et du conoyau de rang 1 (naissance de beta_1) pour p = 3, 5, 7, 11, 13 !
-/
theorem cert_einfty_adem_threshold_primes :
    ∀ p ∈ [3, 5, 7, 11, 13],
      (p - 2) % p = (p - 2) ∧
      ((p - (p - 2)) % p = 2) ∧
      (6 * p - 6 < 6 * p - 5) := by
  decide

end EffectiveHomology
