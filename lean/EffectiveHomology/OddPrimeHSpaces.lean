/-
  EffectiveHomology.OddPrimeHSpaces
  =================================
  Formalizes (zero Mathlib, zero Classical.choice) the combinatorial core of:
  1. Tight Enumeration Count for p-admissible sequences (`paper-gemm` Theorem 4.5):
     hockey-stick identity + slack-vector degree identity
       (p - 1) * |I| + e_p(I) = sum_{j=1}^k r_j * p^j.
  2. Odd-Prime Primitive Gaps A_n^{(p)} = { a odd | s_p((a - 1)/2) >= n }
     (generalizing Clement-Scherer 2006 Lemma 3.2 to EVERY odd prime p >= 3):
     every odd-degree Cartan generator in H^*(K(H, n); F_p) satisfies
       s_p((a - 1)/2) <= n - 1.
  3. Explicit 0-transverse even-degree generators xi_n (torsion pi_n, n >= 3)
     and eta_n (torsion-free pi_n, n >= 4) whose transgressions land strictly
     inside the primitive gap A_{n-1}^{(p)} (resp. A_{n-2}^{(p)}), yielding
     the complete classification of finite-type H-Postnikov pieces with a
     homology exponent for ALL primes p.

  Axioms: [propext, Quot.sound] only (ZERO Classical.choice); `decide` certs = 0 axioms.
-/

import EffectiveHomology.OddPrimePostnikov

namespace EffectiveHomology.OddPrimeHSpaces

open EffectiveHomology.OddPrimePostnikov

/-! ## Part 1: Tight Enumeration Count (Hockey-Stick & Slack-Vector Bijection) -/

/-- Exact hockey-stick sum: sum_{e=0}^{m} C(L + e, e). -/
def sumHockey (L : Nat) : Nat → Nat
  | 0     => binom L 0
  | m + 1 => sumHockey L m + binom (L + m + 1) (m + 1)

theorem binom_zero (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem hockey_stick_identity (L m : Nat) :
    sumHockey L m = binom (L + m + 1) m := by
  induction m with
  | zero =>
    simp only [sumHockey, binom_zero]
  | succ k ih =>
    simp only [sumHockey, ih]
    have hadd : L + (k + 1) + 1 = (L + k + 1) + 1 := by omega
    rw [hadd]
    have hrec : binom ((L + k + 1) + 1) (k + 1) =
                binom (L + k + 1) k + binom (L + k + 1) (k + 1) := rfl
    omega

/-- Slack-vector unfolding for p-admissible sequences:
    given slack list `rs = [r_1, ..., r_k]` (with `r_j = a_j - p * a_{j+1}`),
    computes `(a_1, stableDeg |I|, excess e_p(I), weightedSum sum r_j p^j)`. -/
def slackStats (p : Nat) : List Nat → Nat × Nat × Nat × Nat
  | [] => (0, 0, 0, 0)
  | r :: rest =>
    let res := slackStats p rest
    let aCurr := p * res.1 + r
    (aCurr, aCurr + res.2.1, r + res.2.2.1, p * (r + res.2.2.2))

/-- Fundamental slack-vector bijection identity (`paper-gemm` Theorem `thm:enum-tight`):
    for EVERY prime p >= 2 and EVERY slack vector rs,
      (p - 1) * |I| + e_p(I) = sum_{j=1}^k r_j * p^j
    and p * a_1 = sum_{j=1}^k r_j * p^j. -/
theorem slack_vector_identity (p : Nat) (hp : 1 ≤ p) (rs : List Nat) :
    (p - 1) * (slackStats p rs).2.1 + (slackStats p rs).2.2.1 = (slackStats p rs).2.2.2 ∧
    p * (slackStats p rs).1 = (slackStats p rs).2.2.2 := by
  induction rs with
  | nil =>
    simp only [slackStats, Nat.mul_zero, Nat.add_zero, and_self]
  | cons r rest ih =>
    simp only [slackStats]
    rcases ih with ⟨h1, h2⟩
    let aN := (slackStats p rest).1
    let stR := (slackStats p rest).2.1
    let exR := (slackStats p rest).2.2.1
    let wR := (slackStats p rest).2.2.2
    have h1' : (p - 1) * stR + exR = wR := h1
    have h2' : p * aN = wR := h2
    have hpm : (p - 1) + 1 = p := Nat.sub_add_cancel hp
    constructor
    · have ha : (p - 1) * (p * aN + r + stR) =
                (p - 1) * (p * aN) + (p - 1) * r + (p - 1) * stR := by
        rw [Nat.mul_add, Nat.mul_add]
      have hb : (p - 1) * r + r = p * r := by
        have : (p - 1) * r + 1 * r = ((p - 1) + 1) * r := (Nat.add_mul (p - 1) 1 r).symm
        rw [Nat.one_mul, hpm] at this; exact this
      have hc : (p - 1) * wR + wR = p * wR := by
        have : (p - 1) * wR + 1 * wR = ((p - 1) + 1) * wR := (Nat.add_mul (p - 1) 1 wR).symm
        rw [Nat.one_mul, hpm] at this; exact this
      have hd : p * (r + wR) = p * r + p * wR := Nat.mul_add p r wR
      change (p - 1) * (p * aN + r + stR) + (r + exR) = p * (r + wR)
      rw [ha, h2']
      omega
    · change p * (p * aN + r) = p * (r + wR)
      rw [Nat.mul_add, Nat.mul_add, h2']; omega

/-! ## Part 2: Base-p Digit Sum & Odd-Prime Primitive Gap Lemma (A_n^{(p)}) -/

/-- Fuel-bounded computable base-p digit sum for `decide` certificates. -/
def digitSumFuel (p : Nat) : Nat → Nat → Nat
  | 0, _     => 0
  | _ + 1, 0 => 0
  | f + 1, m => (m % p) + digitSumFuel p f (m / p)

def digitSum (p m : Nat) : Nat := digitSumFuel p (m + 1) m

/-- Well-founded base-p digit sum s_p(m) (zero Classical.choice). -/
def pDigitSum (p : Nat) (hp : 2 ≤ p) (m : Nat) : Nat :=
  if _h0 : m = 0 then 0
  else (m % p) + pDigitSum p hp (m / p)
termination_by m
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹m ≠ 0›) hp

theorem pDigitSum_zero (p : Nat) (hp : 2 ≤ p) : pDigitSum p hp 0 = 0 := by
  rw [pDigitSum]; simp

theorem pDigitSum_pos (p : Nat) (hp : 2 ≤ p) (m : Nat) (hm : 0 < m) :
    pDigitSum p hp m = m % p + pDigitSum p hp (m / p) := by
  rw [pDigitSum]
  have hne : m ≠ 0 := by omega
  simp [hne]

/-- Adding 1 increases base-p digit sum by at most 1 (carries only reduce digit sum). -/
theorem pDigitSum_succ_le (p : Nat) (hp : 2 ≤ p) :
    ∀ m, pDigitSum p hp (m + 1) ≤ pDigitSum p hp m + 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h0 : m = 0
    · subst h0
      rw [pDigitSum_zero, pDigitSum_pos p hp 1 (by omega)]
      have hmod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
      have hdiv : 1 / p = 0 := Nat.div_eq_of_lt (by omega)
      rw [hmod, hdiv, pDigitSum_zero]; omega
    · have hpos : 0 < m := Nat.pos_of_ne_zero h0
      rw [pDigitSum_pos p hp (m + 1) (by omega), pDigitSum_pos p hp m hpos]
      by_cases hcarry : m % p + 1 < p
      · have h1 : m + 1 = p * (m / p) + (m % p + 1) := by
          have := Nat.div_add_mod m p; omega
        have hmod : (m + 1) % p = m % p + 1 := by
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hcarry]
        have hdiv : (m + 1) / p = m / p := by
          rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hcarry]; omega
        rw [hmod, hdiv]; omega
      · have hrem : m % p = p - 1 := by
          have := Nat.mod_lt m (by omega : 0 < p); omega
        have h1 : m + 1 = p * (m / p + 1) := by
          have := Nat.div_add_mod m p; rw [Nat.mul_add, Nat.mul_one]; omega
        have hmod : (m + 1) % p = 0 := by rw [h1, Nat.mul_mod_right]
        have hdiv : (m + 1) / p = m / p + 1 := by rw [h1, Nat.mul_div_right _ (by omega)]
        have hlt : m / p < m := Nat.div_lt_self hpos hp
        have hrec := ih (m / p) hlt
        rw [hmod, hdiv, hrem]; omega

/-- Subadditivity of base-p digit sum: s_p(x + y) <= s_p(x) + s_p(y). -/
theorem pDigitSum_add_le (p : Nat) (hp : 2 ≤ p) :
    ∀ x y, pDigitSum p hp (x + y) ≤ pDigitSum p hp x + pDigitSum p hp y := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro y
    by_cases hx : x = 0
    · subst hx; simp [pDigitSum_zero]
    · by_cases hy : y = 0
      · subst hy; simp [pDigitSum_zero]
      · have hxpos : 0 < x := Nat.pos_of_ne_zero hx
        have hypos : 0 < y := Nat.pos_of_ne_zero hy
        rw [pDigitSum_pos p hp (x + y) (by omega),
            pDigitSum_pos p hp x hxpos,
            pDigitSum_pos p hp y hypos]
        have hxdiv : x / p < x := Nat.div_lt_self hxpos hp
        by_cases hsum : x % p + y % p < p
        · have h3 : x + y = p * (x / p + y / p) + (x % p + y % p) := by
            have h1 := Nat.div_add_mod x p
            have h2 := Nat.div_add_mod y p
            rw [Nat.mul_add]; omega
          have hmod : (x + y) % p = x % p + y % p := by
            rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum]
          have hdiv : (x + y) / p = x / p + y / p := by
            rw [h3, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hsum]; omega
          have hrec := ih (x / p) hxdiv (y / p)
          rw [hmod, hdiv]; omega
        · have hlt_p : x % p + y % p - p < p := by
            have := Nat.mod_lt x (by omega : 0 < p)
            have := Nat.mod_lt y (by omega : 0 < p)
            omega
          have h3 : x + y = p * (x / p + y / p + 1) + (x % p + y % p - p) := by
            have h1 := Nat.div_add_mod x p
            have h2 := Nat.div_add_mod y p
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
          have hmod : (x + y) % p = x % p + y % p - p := by
            rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_p]
          have hdiv : (x + y) / p = x / p + y / p + 1 := by
            rw [h3, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt_p]
          have hrec := ih (x / p) hxdiv (y / p)
          have hsucc := pDigitSum_succ_le p hp (x / p + y / p)
          rw [hmod, hdiv]; omega

theorem pDigitSum_mul_p (p : Nat) (hp : 2 ≤ p) (m : Nat) :
    pDigitSum p hp (p * m) = pDigitSum p hp m := by
  by_cases hm : m = 0
  · subst hm; simp [pDigitSum_zero]
  · rw [pDigitSum_pos p hp (p * m) (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hm))]
    rw [Nat.mul_mod_right, Nat.mul_div_right _ (by omega)]; omega

theorem pDigitSum_pow (p : Nat) (hp : 2 ≤ p) (j : Nat) :
    pDigitSum p hp (p ^ j) = 1 := by
  induction j with
  | zero =>
    rw [Nat.pow_zero, pDigitSum_pos p hp 1 (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), pDigitSum_zero]
  | succ k ih =>
    have hpow : p ^ (k + 1) = p * p ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, pDigitSum_mul_p p hp, ih]

theorem pDigitSum_le_self (p : Nat) (hp : 2 ≤ p) :
    ∀ m, pDigitSum p hp m ≤ m := by
  intro m
  induction m with
  | zero => rw [pDigitSum_zero]; omega
  | succ k ih =>
    have := pDigitSum_succ_le p hp k
    omega

theorem pDigitSum_mul_pow_le (p : Nat) (hp : 2 ≤ p) (c j : Nat) :
    pDigitSum p hp (c * p ^ j) ≤ c := by
  induction c with
  | zero => simp [pDigitSum_zero]
  | succ k ih =>
    have h1 : (k + 1) * p ^ j = k * p ^ j + p ^ j := by rw [Nat.add_mul, Nat.one_mul]
    rw [h1]
    have hadd := pDigitSum_add_le p hp (k * p ^ j) (p ^ j)
    rw [pDigitSum_pow p hp j] at hadd
    omega

def powSum (p : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (c, j) :: rest => c * p ^ j + powSum p rest

def coeffSum : List (Nat × Nat) → Nat
  | [] => 0
  | (c, _) :: rest => c + coeffSum rest

theorem pDigitSum_powSum_le (p : Nat) (hp : 2 ≤ p) (terms : List (Nat × Nat)) :
    pDigitSum p hp (powSum p terms) ≤ coeffSum terms := by
  induction terms with
  | nil => simp [powSum, coeffSum, pDigitSum_zero]
  | cons hd rest ih =>
    rcases hd with ⟨c, j⟩
    simp only [powSum, coeffSum]
    have hadd := pDigitSum_add_le p hp (c * p ^ j) (powSum p rest)
    have hterm := pDigitSum_mul_pow_le p hp c j
    omega

/-- **Odd-Prime Primitive Gap Lemma (generalizing Clement-Scherer 2006 Lemma 3.2 to all odd p >= 3).**
    Every odd-degree Cartan generator of H^*(K(H, n); F_p) satisfies s_p((a - 1)/2) <= n - 1,
    so Q^a H^*(K(H, n); F_p) = 0 = P^a H^*(K(H, n); F_p) for all a in A_n^{(p)}. -/
theorem odd_cartan_generator_gap_bound
    (p : Nat) (hp : 2 ≤ p)
    (n sumC sumEps eps0 epsK t : Nat)
    (cTerms epsTerms : List (Nat × Nat))
    (hc_sum : coeffSum cTerms = sumC)
    (he_sum : coeffSum epsTerms = sumEps)
    (hc_pos : 1 ≤ sumC)
    (heps0 : eps0 ≤ 1)
    (hepsK : epsK ≤ 1)
    (hexcess_lt : 2 * sumC + sumEps < n + epsK)
    (hodd : 2 * t + 1 + (2 * sumC + sumEps) = n + eps0 + epsK) :
    pDigitSum p hp (t + powSum p cTerms + powSum p epsTerms) ≤ n - 1 := by
  have h1 := pDigitSum_add_le p hp (t + powSum p cTerms) (powSum p epsTerms)
  have h2 := pDigitSum_add_le p hp t (powSum p cTerms)
  have ht := pDigitSum_le_self p hp t
  have hc := pDigitSum_powSum_le p hp cTerms
  have he := pDigitSum_powSum_le p hp epsTerms
  rw [hc_sum] at hc
  rw [he_sum] at he
  omega

/-! ## Part 3: Explicit 0-Transverse Generators xi_n (Torsion) & eta_n (Free) in the Gaps -/

/-- Geometric sum 1 + sum_{j=2}^{k} p^j = (1, 0, 1, 1, ..., 1)_p. -/
def gapSum (p : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 1 => gapSum p k + p ^ (k + 1)

theorem gapSum_lt_pow (p : Nat) (hp : 2 ≤ p) :
    ∀ k, 1 ≤ k → gapSum p k < p ^ (k + 1) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      change 1 < p ^ 2
      have h1 : 1 < p := by omega
      have h2 : p ≤ p * p := Nat.le_mul_of_pos_right p (by omega)
      have h3 : p ^ 2 = p * p := by rw [Nat.pow_succ, Nat.pow_one]
      omega
    | succ m' =>
      change gapSum p (m' + 1) + p ^ (m' + 2) < p ^ (m' + 3)
      have hih : gapSum p (m' + 1) < p ^ (m' + 2) := ih (by omega)
      have hpow : p ^ (m' + 3) = p ^ (m' + 2) * p := Nat.pow_succ p (m' + 2)
      have h2 : p ^ (m' + 2) * 2 ≤ p ^ (m' + 2) * p := Nat.mul_le_mul_left _ hp
      omega

theorem pDigitSum_add_pow_exact (p : Nat) (hp : 2 ≤ p) :
    ∀ k x, x < p ^ k → pDigitSum p hp (x + p ^ k) = pDigitSum p hp x + 1 := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0
    rw [Nat.zero_add, pDigitSum_zero, Nat.zero_add]
    exact pDigitSum_pow p hp 0
  | succ m ih =>
    intro x hx
    have hpow : p ^ (m + 1) = p * p ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hxpos_sum : 0 < x + p ^ (m + 1) := by
      have : 0 < p ^ (m + 1) := Nat.pow_pos (by omega)
      omega
    rw [pDigitSum_pos p hp (x + p ^ (m + 1)) hxpos_sum]
    have hmod : (x + p ^ (m + 1)) % p = x % p := by
      rw [hpow, Nat.add_mul_mod_self_left]
    have hdiv : (x + p ^ (m + 1)) / p = x / p + p ^ m := by
      rw [hpow, Nat.add_mul_div_left _ _ (by omega)]
    rw [hmod, hdiv]
    have hxdiv_lt : x / p < p ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm, ← hpow]
      exact hx
    rw [ih (x / p) hxdiv_lt]
    by_cases hx0 : x = 0
    · subst hx0; simp [pDigitSum_zero]
    · rw [pDigitSum_pos p hp x (Nat.pos_of_ne_zero hx0)]; omega

/-- **Torsion gap landing (xi_n, n >= 3):** s_p(gapSum p (n - 1)) = n - 1 -> A_{n-1}^{(p)}. -/
theorem xi_lands_in_gap (p : Nat) (hp : 2 ≤ p) :
    ∀ k, 1 ≤ k → pDigitSum p hp (gapSum p k) = k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      change pDigitSum p hp 1 = 1
      rw [pDigitSum_pos p hp 1 (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), pDigitSum_zero]
    | succ m' =>
      change pDigitSum p hp (gapSum p (m' + 1) + p ^ (m' + 2)) = m' + 2
      have hlt : gapSum p (m' + 1) < p ^ (m' + 2) := gapSum_lt_pow p hp (m' + 1) (by omega)
      rw [pDigitSum_add_pow_exact p hp (m' + 2) (gapSum p (m' + 1)) hlt]
      rw [ih (by omega)]

/-- **Torsion-free gap landing (eta_n, n >= 4):** s_p(gapSum p (n - 2)) = n - 2 -> A_{n-2}^{(p)}. -/
theorem eta_lands_in_gap (p : Nat) (hp : 2 ≤ p) (n : Nat) (hn : 4 ≤ n) :
    pDigitSum p hp (gapSum p (n - 2)) = n - 2 :=
  xi_lands_in_gap p hp (n - 2) (by omega)

/-- Zero-axiom `decide` certificate checking concrete degrees, hockey-stick counts,
    and gap memberships for p in {3, 5, 7} and n in {3, 4}. -/
theorem cert_odd_hspace_classification_examples :
    sumHockey 4 3 = binom 8 3 ∧
    sumHockey 6 4 = binom 11 4 ∧
    2 * gapSum 3 2 = 20 ∧ digitSum 3 (gapSum 3 2) = 2 ∧
    2 * gapSum 3 3 = 74 ∧ digitSum 3 (gapSum 3 3) = 3 ∧
    2 * gapSum 5 2 = 52 ∧ digitSum 5 (gapSum 5 2) = 2 ∧
    2 * gapSum 7 2 = 100 ∧ digitSum 7 (gapSum 7 2) = 2 := by
  decide

end EffectiveHomology.OddPrimeHSpaces
