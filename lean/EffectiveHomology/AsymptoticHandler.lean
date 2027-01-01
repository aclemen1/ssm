/-
  EffectiveHomology.AsymptoticHandler
  Plug-and-play asymptotic CPU time and peak-memory (space) complexity handler
  with BOTH lower bounds (Big-Omega) and upper bounds (Big-O) for every
  computation built on `FreeEff Sig`.

  Key mathematical features (zero Mathlib, zero sorry, zero native_decide):
  1. Standard Landau asymptotic predicates `IsBigO`, `IsBigOmega`, `IsBigTheta`
     with full closure laws (reflexivity, transitivity, sum, max, product, scaling).
  2. Symbolic growth-class algebra `GrowthClass` (`const`, `log`, `poly d`,
     `polyLog d k`, `exp b`, `doubleExp`) with exact semantics `evalGrowth`,
     proved dominance hierarchy (`poly_le_exp`, `exp_le_doubleExp`, etc.),
     and closed composition (`gSum`, `gMul`, `gComp`).
  3. Asymmetric CPU-vs-Memory resource monoid `ResourceCost`:
     - Sequential composition (`seq`): CPU time ADDS (`t1 + t2`),
       peak memory takes MAX (`max m1 m2`, modeling reuse/deallocation of temporaries);
     - Retained / parallel composition (`par`): CPU adds, memory ADDS (`m1 + m2`).
  4. Parametric bilateral asymptotic resource intervals `AsympProfile` tracking
     simultaneously:
       - CPU lower bound `Omega(cpuLo)` and upper bound `O(cpuHi)`,
       - Peak-memory lower bound `Omega(memLo)` and upper bound `O(memHi)`.
  5. Universal handler soundness theorem `asymp_handler_sound`:
     for ANY effect signature `Sig` and ANY program `prog : FreeEff Sig α`,
     the concrete `(cpu, peakMem)` execution across size parameter `n : Nat`
     is guaranteed to lie simultaneously in:
       `Omega(cpuLo) ∩ O(cpuHi)` for CPU time, AND
       `Omega(memLo) ∩ O(memHi)` for peak memory.
  6. Universal Time-Space Theorem (`space_le_time_from_zero`):
     whenever each primitive allocates at most `K` memory units per CPU step,
     `peakMem(prog) ≤ K * cpu(prog)` uniformly, hence `O(f)` CPU implies `O(f)`
     memory; conversely, certified examples separate `Theta(n)` CPU from
     `Theta(1)` peak memory (e.g. `W_294` wreath collapse & iterative solvers).
-/
import EffectiveHomology.MonadStack
import EffectiveHomology.ComplexityHandler

namespace EffectiveHomology.AsymptoticHandler

open EffectiveHomology
open EffectiveHomology.MonadStack

/-! ### 1. Standard Landau Asymptotic Predicates (Big-O, Big-Omega, Big-Theta) -/

/-- `T ∈ O(g)`: there exist `c > 0` and `n₀` such that `∀ n ≥ n₀, T n ≤ c * g n`. -/
def IsBigO (T g : Nat → Nat) : Prop :=
  ∃ c n₀ : Nat, 0 < c ∧ ∀ n : Nat, n₀ ≤ n → T n ≤ c * g n

/-- `T ∈ Ω(g)`: there exist `c > 0` and `n₀` such that `∀ n ≥ n₀, g n ≤ c * T n`. -/
def IsBigOmega (T g : Nat → Nat) : Prop :=
  ∃ c n₀ : Nat, 0 < c ∧ ∀ n : Nat, n₀ ≤ n → g n ≤ c * T n

/-- `T ∈ Θ(g)`: simultaneous lower bound `Ω(g)` and upper bound `O(g)`. -/
def IsBigTheta (T g : Nat → Nat) : Prop :=
  IsBigOmega T g ∧ IsBigO T g

theorem isBigO_refl (f : Nat → Nat) : IsBigO f f :=
  ⟨1, 0, Nat.zero_lt_one, fun n _ => by rw [Nat.one_mul]; exact Nat.le_refl _⟩

theorem isBigOmega_refl (f : Nat → Nat) : IsBigOmega f f :=
  ⟨1, 0, Nat.zero_lt_one, fun n _ => by rw [Nat.one_mul]; exact Nat.le_refl _⟩

theorem isBigTheta_refl (f : Nat → Nat) : IsBigTheta f f :=
  ⟨isBigOmega_refl f, isBigO_refl f⟩

theorem isBigO_trans {f g h : Nat → Nat} (h1 : IsBigO f g) (h2 : IsBigO g h) :
    IsBigO f h := by
  rcases h1 with ⟨c1, n1, hc1, hf⟩
  rcases h2 with ⟨c2, n2, hc2, hg⟩
  refine ⟨c1 * c2, max n1 n2, Nat.mul_pos hc1 hc2, fun n hn => ?_⟩
  have hn1 : n1 ≤ n := Nat.le_trans (Nat.le_max_left n1 n2) hn
  have hn2 : n2 ≤ n := Nat.le_trans (Nat.le_max_right n1 n2) hn
  calc
    f n ≤ c1 * g n := hf n hn1
    _ ≤ c1 * (c2 * h n) := Nat.mul_le_mul_left c1 (hg n hn2)
    _ = (c1 * c2) * h n := (Nat.mul_assoc c1 c2 (h n)).symm

theorem isBigOmega_trans {f g h : Nat → Nat} (h1 : IsBigOmega f g) (h2 : IsBigOmega g h) :
    IsBigOmega f h := by
  rcases h1 with ⟨c1, n1, hc1, hf⟩
  rcases h2 with ⟨c2, n2, hc2, hg⟩
  refine ⟨c2 * c1, max n1 n2, Nat.mul_pos hc2 hc1, fun n hn => ?_⟩
  have hn1 : n1 ≤ n := Nat.le_trans (Nat.le_max_left n1 n2) hn
  have hn2 : n2 ≤ n := Nat.le_trans (Nat.le_max_right n1 n2) hn
  calc
    h n ≤ c2 * g n := hg n hn2
    _ ≤ c2 * (c1 * f n) := Nat.mul_le_mul_left c2 (hf n hn1)
    _ = (c2 * c1) * f n := (Nat.mul_assoc c2 c1 (f n)).symm

theorem isBigO_add {f1 f2 g1 g2 : Nat → Nat}
    (h1 : IsBigO f1 g1) (h2 : IsBigO f2 g2) :
    IsBigO (fun n => f1 n + f2 n) (fun n => max (g1 n) (g2 n)) := by
  rcases h1 with ⟨c1, n1, hc1, hf1⟩
  rcases h2 with ⟨c2, n2, hc2, hf2⟩
  refine ⟨c1 + c2, max n1 n2, Nat.add_pos_left hc1 c2, fun n hn => ?_⟩
  have hn1 : n1 ≤ n := Nat.le_trans (Nat.le_max_left n1 n2) hn
  have hn2 : n2 ≤ n := Nat.le_trans (Nat.le_max_right n1 n2) hn
  have hm1 : c1 * g1 n ≤ c1 * max (g1 n) (g2 n) :=
    Nat.mul_le_mul_left c1 (Nat.le_max_left _ _)
  have hm2 : c2 * g2 n ≤ c2 * max (g1 n) (g2 n) :=
    Nat.mul_le_mul_left c2 (Nat.le_max_right _ _)
  calc
    f1 n + f2 n ≤ c1 * g1 n + c2 * g2 n := Nat.add_le_add (hf1 n hn1) (hf2 n hn2)
    _ ≤ c1 * max (g1 n) (g2 n) + c2 * max (g1 n) (g2 n) := Nat.add_le_add hm1 hm2
    _ = (c1 + c2) * max (g1 n) (g2 n) := (Nat.add_mul c1 c2 _).symm

theorem isBigO_max {f1 f2 g1 g2 : Nat → Nat}
    (h1 : IsBigO f1 g1) (h2 : IsBigO f2 g2) :
    IsBigO (fun n => max (f1 n) (f2 n)) (fun n => max (g1 n) (g2 n)) := by
  rcases h1 with ⟨c1, n1, hc1, hf1⟩
  rcases h2 with ⟨c2, n2, hc2, hf2⟩
  refine ⟨max c1 c2, max n1 n2, Nat.lt_of_lt_of_le hc1 (Nat.le_max_left c1 c2), fun n hn => ?_⟩
  have hn1 : n1 ≤ n := Nat.le_trans (Nat.le_max_left n1 n2) hn
  have hn2 : n2 ≤ n := Nat.le_trans (Nat.le_max_right n1 n2) hn
  apply Nat.max_le.mpr
  constructor
  · calc
      f1 n ≤ c1 * g1 n := hf1 n hn1
      _ ≤ max c1 c2 * max (g1 n) (g2 n) :=
        Nat.mul_le_mul (Nat.le_max_left c1 c2) (Nat.le_max_left _ _)
  · calc
      f2 n ≤ c2 * g2 n := hf2 n hn2
      _ ≤ max c1 c2 * max (g1 n) (g2 n) :=
        Nat.mul_le_mul (Nat.le_max_right c1 c2) (Nat.le_max_right _ _)

theorem isBigOmega_add {f1 f2 g1 g2 : Nat → Nat}
    (h1 : IsBigOmega f1 g1) (h2 : IsBigOmega f2 g2) :
    IsBigOmega (fun n => f1 n + f2 n) (fun n => max (g1 n) (g2 n)) := by
  rcases h1 with ⟨c1, n1, hc1, hf1⟩
  rcases h2 with ⟨c2, n2, hc2, hf2⟩
  refine ⟨max c1 c2, max n1 n2, Nat.lt_of_lt_of_le hc1 (Nat.le_max_left c1 c2), fun n hn => ?_⟩
  have hn1 : n1 ≤ n := Nat.le_trans (Nat.le_max_left n1 n2) hn
  have hn2 : n2 ≤ n := Nat.le_trans (Nat.le_max_right n1 n2) hn
  apply Nat.max_le.mpr
  constructor
  · calc
      g1 n ≤ c1 * f1 n := hf1 n hn1
      _ ≤ max c1 c2 * (f1 n + f2 n) :=
        Nat.mul_le_mul (Nat.le_max_left c1 c2) (Nat.le_add_right _ _)
  · calc
      g2 n ≤ c2 * f2 n := hf2 n hn2
      _ ≤ max c1 c2 * (f1 n + f2 n) :=
        Nat.mul_le_mul (Nat.le_max_right c1 c2) (Nat.le_add_left _ _)

theorem isBigOmega_max {f1 f2 g1 g2 : Nat → Nat}
    (h1 : IsBigOmega f1 g1) (h2 : IsBigOmega f2 g2) :
    IsBigOmega (fun n => max (f1 n) (f2 n)) (fun n => max (g1 n) (g2 n)) := by
  rcases h1 with ⟨c1, n1, hc1, hf1⟩
  rcases h2 with ⟨c2, n2, hc2, hf2⟩
  refine ⟨max c1 c2, max n1 n2, Nat.lt_of_lt_of_le hc1 (Nat.le_max_left c1 c2), fun n hn => ?_⟩
  have hn1 : n1 ≤ n := Nat.le_trans (Nat.le_max_left n1 n2) hn
  have hn2 : n2 ≤ n := Nat.le_trans (Nat.le_max_right n1 n2) hn
  apply Nat.max_le.mpr
  constructor
  · calc
      g1 n ≤ c1 * f1 n := hf1 n hn1
      _ ≤ max c1 c2 * max (f1 n) (f2 n) :=
        Nat.mul_le_mul (Nat.le_max_left c1 c2) (Nat.le_max_left _ _)
  · calc
      g2 n ≤ c2 * f2 n := hf2 n hn2
      _ ≤ max c1 c2 * max (f1 n) (f2 n) :=
        Nat.mul_le_mul (Nat.le_max_right c1 c2) (Nat.le_max_right _ _)

theorem isBigO_mul {f1 f2 g1 g2 : Nat → Nat}
    (h1 : IsBigO f1 g1) (h2 : IsBigO f2 g2) :
    IsBigO (fun n => f1 n * f2 n) (fun n => g1 n * g2 n) := by
  rcases h1 with ⟨c1, n1, hc1, hf1⟩
  rcases h2 with ⟨c2, n2, hc2, hf2⟩
  refine ⟨c1 * c2, max n1 n2, Nat.mul_pos hc1 hc2, fun n hn => ?_⟩
  have hn1 : n1 ≤ n := Nat.le_trans (Nat.le_max_left n1 n2) hn
  have hn2 : n2 ≤ n := Nat.le_trans (Nat.le_max_right n1 n2) hn
  have hm := Nat.mul_le_mul (hf1 n hn1) (hf2 n hn2)
  have hre : (c1 * g1 n) * (c2 * g2 n) = (c1 * c2) * (g1 n * g2 n) := by
    rw [Nat.mul_assoc c1 (g1 n) (c2 * g2 n)]
    rw [← Nat.mul_assoc (g1 n) c2 (g2 n)]
    rw [Nat.mul_comm (g1 n) c2]
    rw [Nat.mul_assoc c2 (g1 n) (g2 n)]
    rw [← Nat.mul_assoc c1 c2 (g1 n * g2 n)]
  rw [← hre]
  exact hm

theorem isBigOmega_mul {f1 f2 g1 g2 : Nat → Nat}
    (h1 : IsBigOmega f1 g1) (h2 : IsBigOmega f2 g2) :
    IsBigOmega (fun n => f1 n * f2 n) (fun n => g1 n * g2 n) := by
  rcases h1 with ⟨c1, n1, hc1, hf1⟩
  rcases h2 with ⟨c2, n2, hc2, hf2⟩
  refine ⟨c1 * c2, max n1 n2, Nat.mul_pos hc1 hc2, fun n hn => ?_⟩
  have hn1 : n1 ≤ n := Nat.le_trans (Nat.le_max_left n1 n2) hn
  have hn2 : n2 ≤ n := Nat.le_trans (Nat.le_max_right n1 n2) hn
  have hm := Nat.mul_le_mul (hf1 n hn1) (hf2 n hn2)
  have hre : (c1 * f1 n) * (c2 * f2 n) = (c1 * c2) * (f1 n * f2 n) := by
    rw [Nat.mul_assoc c1 (f1 n) (c2 * f2 n)]
    rw [← Nat.mul_assoc (f1 n) c2 (f2 n)]
    rw [Nat.mul_comm (f1 n) c2]
    rw [Nat.mul_assoc c2 (f1 n) (f2 n)]
    rw [← Nat.mul_assoc c1 c2 (f1 n * f2 n)]
  rw [← hre]
  exact hm

/-! ### 2. Symbolic Asymptotic Growth Classes (`GrowthClass`) -/

/-- Integer floor base-2 logarithm `log2Fuel k m`, always ≥ 1 on `m ≥ 2`. -/
def log2Fuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m => if m < 2 then 0 else 1 + log2Fuel fuel (m / 2)

/-- `log2Plus2 n := max 1 ⌊log₂(n + 2)⌋`. -/
def log2Plus2 (n : Nat) : Nat :=
  log2Fuel (n + 2) (n + 2)

theorem log2Fuel_le_self : ∀ fuel m : Nat, log2Fuel fuel m ≤ m
  | 0, _ => Nat.zero_le _
  | fuel + 1, m => by
    unfold log2Fuel
    by_cases h : m < 2
    · simp only [h, ite_true]; exact Nat.zero_le _
    · simp only [h, ite_false]
      have hm2 : 2 ≤ m := Nat.not_lt.mp h
      have ih := log2Fuel_le_self fuel (m / 2)
      have hdiv : 1 + m / 2 ≤ m := by omega
      exact Nat.le_trans (Nat.add_le_add_left ih 1) hdiv

theorem log2Plus2_pos (n : Nat) : 1 ≤ log2Plus2 n := by
  unfold log2Plus2 log2Fuel
  have h : ¬ (n + 2 < 2) := by omega
  simp only [h, ite_false]
  omega

theorem log2Plus2_le (n : Nat) : log2Plus2 n ≤ n + 2 :=
  log2Fuel_le_self (n + 2) (n + 2)

/--
  Canonical symbolic asymptotic growth classes covering all algorithms in the
  Core framework:
  - `const`        : `Θ(1)`
  - `polyLog d k`  : `Θ((n+1)^d · (log₂(n+2))^k)`  (includes `log` = `polyLog 0 1`, `poly d` = `polyLog d 0`)
  - `exp b`        : `Θ((b+2)^n)`  (base `b + 2 ≥ 2`)
  - `doubleExp`    : `Θ(2^(2^n))`
-/
inductive GrowthClass where
  | const     : GrowthClass
  | polyLog   : Nat → Nat → GrowthClass
  | exp       : Nat → GrowthClass
  | doubleExp : GrowthClass
  deriving DecidableEq, Repr

namespace GrowthClass

/-- Shorthand for `Θ(log n)`. -/
def log : GrowthClass := .polyLog 0 1

/-- Shorthand for `Θ(n^d)`. -/
def poly (d : Nat) : GrowthClass := .polyLog d 0

/-- Shorthand for `Θ(2^n)`. -/
def exp2 : GrowthClass := .exp 0

/-- Exact canonical representative function `evalGrowth : GrowthClass → Nat → Nat`. -/
def eval : GrowthClass → Nat → Nat
  | .const        , _ => 1
  | .polyLog d k  , n => (n + 1) ^ d * (log2Plus2 n) ^ k
  | .exp b        , n => (b + 2) ^ n
  | .doubleExp    , n => 2 ^ (2 ^ n)

theorem eval_pos (g : GrowthClass) (n : Nat) : 0 < g.eval n := by
  cases g with
  | const => exact Nat.zero_lt_one
  | polyLog d k =>
    exact Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n)) (Nat.pow_pos (log2Plus2_pos n))
  | exp b =>
    exact Nat.pow_pos (by omega)
  | doubleExp =>
    exact Nat.pow_pos (by omega)

/-- Total linear order on symbolic growth classes (exact asymptotic hierarchy). -/
def rank : GrowthClass → Nat × Nat × Nat
  | .const        => (0, 0, 0)
  | .polyLog d k  => (1, d, k)
  | .exp b        => (2, b, 0)
  | .doubleExp    => (3, 0, 0)

def le (g₁ g₂ : GrowthClass) : Bool :=
  let (a1, b1, c1) := rank g₁
  let (a2, b2, c2) := rank g₂
  if a1 ≠ a2 then decide (a1 < a2)
  else if b1 ≠ b2 then decide (b1 < b2)
  else decide (c1 ≤ c2)

/-- Asymptotic maximum / sum of two growth classes. -/
def gMax (g₁ g₂ : GrowthClass) : GrowthClass :=
  if le g₁ g₂ then g₂ else g₁

/-- Asymptotic product of two growth classes. -/
def gMul : GrowthClass → GrowthClass → GrowthClass
  | .const, g => g
  | g, .const => g
  | .polyLog d1 k1, .polyLog d2 k2 => .polyLog (d1 + d2) (k1 + k2)
  | .exp b1, .exp b2 => .exp ((b1 + 2) * (b2 + 2) - 2)
  | .exp b, .polyLog _ _ => .exp (b + 1)
  | .polyLog _ _, .exp b => .exp (b + 1)
  | .doubleExp, _ => .doubleExp
  | _, .doubleExp => .doubleExp

/-- Symbolic composition `g₁ ∘ g₂` reflecting Dialectica sequential composition `β₁ ∘ β₂`. -/
def gComp : GrowthClass → GrowthClass → GrowthClass
  | .const, _ => .const
  | _, .const => .const
  | .polyLog d1 _, .polyLog d2 _ => .polyLog (d1 * d2 + 1) 0
  | .exp b, .polyLog 0 _ => .poly (b + 2)
  | .exp b, .polyLog 1 0 => .exp b
  | .exp _, .polyLog _ _ => .doubleExp
  | .polyLog d _, .exp b => .exp ((b + 2) ^ d - 2)
  | .exp _, .exp _ => .doubleExp
  | .doubleExp, _ => .doubleExp
  | _, .doubleExp => .doubleExp

/-- Key dominance lemma: every polynomial `(n+1)^d` is `O(2^n)`. -/
theorem poly_isBigO_exp2 (d : Nat) :
    IsBigO (fun n => (n + 1) ^ d) (fun n => 2 ^ n) := by
  refine ⟨(d + 1) ^ d, 0, Nat.pow_pos (Nat.succ_pos d), fun n _ => ?_⟩
  let q := n / (d + 1)
  have hq1 : n + 1 ≤ (d + 1) * (q + 1) := by
    have hdm : (d + 1) * q + n % (d + 1) = n := Nat.div_add_mod n (d + 1)
    have hmod : n % (d + 1) < d + 1 := Nat.mod_lt n (Nat.succ_pos d)
    have hmul : (d + 1) * (q + 1) = (d + 1) * q + (d + 1) := Nat.mul_succ (d + 1) q
    omega
  have h2q : q + 1 ≤ 2 ^ q := by
    induction q with
    | zero => omega
    | succ m ih =>
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      have hpos : 1 ≤ 2 ^ m := Nat.pow_pos (by omega)
      omega
  have hstep : n + 1 ≤ (d + 1) * 2 ^ q :=
    Nat.le_trans hq1 (Nat.mul_le_mul_left (d + 1) h2q)
  have hpow : (n + 1) ^ d ≤ ((d + 1) * 2 ^ q) ^ d :=
    Nat.pow_le_pow_left hstep d
  have hsplit : ((d + 1) * 2 ^ q) ^ d = (d + 1) ^ d * (2 ^ q) ^ d :=
    Nat.mul_pow (d + 1) (2 ^ q) d
  have hqd : q * d ≤ n := by
    have hdm : (d + 1) * q ≤ n := Nat.mul_div_le n (d + 1)
    have hqle : q * d ≤ (d + 1) * q := by
      rw [Nat.mul_comm q d]
      exact Nat.mul_le_mul_right q (Nat.le_succ d)
    exact Nat.le_trans hqle hdm
  calc
    (n + 1) ^ d ≤ (d + 1) ^ d * (2 ^ q) ^ d := by rw [← hsplit]; exact hpow
    _ = (d + 1) ^ d * 2 ^ (q * d) := by rw [Nat.pow_mul]
    _ ≤ (d + 1) ^ d * 2 ^ n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hqd)

/-- Every `polyLog d k` is `O(2^n)` (and therefore `O((b+2)^n)` for every `b`). -/
theorem polyLog_isBigO_exp (d k b : Nat) :
    IsBigO (eval (.polyLog d k)) (eval (.exp b)) := by
  have h1 : IsBigO (eval (.polyLog d k)) (fun n => (n + 1) ^ (d + k)) := by
    refine ⟨2 ^ k, 0, Nat.pow_pos (by omega), fun n _ => ?_⟩
    unfold eval
    have hlog : log2Plus2 n ≤ 2 * (n + 1) := by
      have := log2Plus2_le n
      omega
    have hlp : (log2Plus2 n) ^ k ≤ 2 ^ k * (n + 1) ^ k := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left hlog k
    calc
      (n + 1) ^ d * (log2Plus2 n) ^ k
          ≤ (n + 1) ^ d * (2 ^ k * (n + 1) ^ k) := Nat.mul_le_mul_left _ hlp
      _ = 2 ^ k * ((n + 1) ^ d * (n + 1) ^ k) := by
            rw [← Nat.mul_assoc, Nat.mul_comm ((n + 1) ^ d) (2 ^ k), Nat.mul_assoc]
      _ = 2 ^ k * (n + 1) ^ (d + k) := by rw [Nat.pow_add]
  have h2 : IsBigO (fun n => (n + 1) ^ (d + k)) (fun n => 2 ^ n) :=
    poly_isBigO_exp2 (d + k)
  have h3 : IsBigO (fun n => 2 ^ n) (eval (.exp b)) := by
    refine ⟨1, 0, Nat.zero_lt_one, fun n _ => ?_⟩
    rw [Nat.one_mul]
    unfold eval
    exact Nat.pow_le_pow_left (by omega) n
  exact isBigO_trans (isBigO_trans h1 h2) h3

/-- Every exponential `(b+2)^n` is `O(2^(2^n))` (`doubleExp`). -/
theorem exp_isBigO_doubleExp (b : Nat) :
    IsBigO (eval (.exp b)) (eval .doubleExp) := by
  -- Pick t such that b + 2 ≤ 2^t (namely t = b + 2). Then (b+2)^n ≤ 2^(t * n).
  -- For n ≥ t, n * t ≤ 2^n? Better: for n ≥ 2*(b+2), t * n ≤ 2^n!
  -- Actually `n + 1 ≤ 2^n`, and `poly_isBigO_exp2 1` gives `n + 1 ≤ 2^n`,
  -- wait: `(b + 2) * n ≤ 2^n` holds for all `n ≥ n₀`! Let's use `poly_isBigO_exp2`!
  -- Since `t * n ≤ c * 2^n` isn't in the exponent; we need `t * n ≤ 2^n` directly.
  -- Use `k = b + 2`: if `n ≥ 2*k + 4`, let `q = n / 2`; actually `k * n ≤ 2^n` for `n ≥ 2 * (k + 1)`?
  -- Check: for `n ≥ k`, `k * n ≤ n^2 ≤ 2^n` for `n ≥ 4`!
  -- Let's prove `∀ n ≥ 4, n * n ≤ 2 ^ n` cleanly by induction!
  have hsq : ∀ n : Nat, 4 ≤ n → n * n ≤ 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm4 : m < 4
      · have hm3 : m = 3 := by omega
        subst hm3; decide
      · have hge : 4 ≤ m := Nat.not_lt.mp hm4
        have ihm := ih hge
        have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
        have hlin : 2 * m + 1 ≤ m * m := by
          have : 4 * m ≤ m * m := Nat.mul_le_mul_right m hge
          omega
        have hexp : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by
          rw [Nat.succ_mul, Nat.mul_succ]; omega
        omega
  refine ⟨1, max 4 (b + 2), Nat.zero_lt_one, fun n hn => ?_⟩
  rw [Nat.one_mul]
  unfold eval
  have hn4 : 4 ≤ n := Nat.le_trans (Nat.le_max_left 4 (b + 2)) hn
  have hnb : b + 2 ≤ n := Nat.le_trans (Nat.le_max_right 4 (b + 2)) hn
  have hbase : b + 2 ≤ 2 ^ (b + 2) := by
    have hlt : ∀ m : Nat, m ≤ 2 ^ m := by
      intro m; induction m with
      | zero => omega
      | succ k ih =>
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)
        omega
    exact hlt (b + 2)
  have hexp_le : (b + 2) * n ≤ 2 ^ n :=
    Nat.le_trans (Nat.mul_le_mul_right n hnb) (hsq n hn4)
  calc
    (b + 2) ^ n ≤ (2 ^ (b + 2)) ^ n := Nat.pow_le_pow_left hbase n
    _ = 2 ^ ((b + 2) * n) := (Nat.pow_mul 2 (b + 2) n).symm
    _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by omega) hexp_le

end GrowthClass

/-! ### 3. Asymmetric CPU-Time & Peak-Memory Resource Monoid -/

/--
  Concrete runtime measurement separating CPU time from peak memory (space):
  - `cpuOps`  : cumulative elementary operations (ADDITIVE in sequence),
  - `peakMem` : high-water mark of live memory cells (MAX in sequence when
                intermediate buffers are released, ADDITIVE when held simultaneously).
-/
structure ResourceCost where
  cpuOps  : Nat
  peakMem : Nat
  deriving DecidableEq, Repr

namespace ResourceCost

def zero : ResourceCost := ⟨0, 0⟩

/-- Sequential composition (`P ;; Q`): CPU time adds, peak memory takes `max`. -/
def seq (a b : ResourceCost) : ResourceCost :=
  ⟨a.cpuOps + b.cpuOps, max a.peakMem b.peakMem⟩

/-- Parallel / retained-state composition (`P ∥ Q`): both CPU and live memory add. -/
def par (a b : ResourceCost) : ResourceCost :=
  ⟨a.cpuOps + b.cpuOps, a.peakMem + b.peakMem⟩

theorem seq_zero_left (a : ResourceCost) : seq zero a = a := by
  cases a; simp [seq, zero]

theorem seq_zero_right (a : ResourceCost) : seq a zero = a := by
  cases a; simp [seq, zero]

theorem seq_assoc (a b c : ResourceCost) : seq (seq a b) c = seq a (seq b c) := by
  cases a; cases b; cases c
  simp [seq, Nat.add_assoc, Nat.max_assoc]

end ResourceCost

/-- Effective monoid of concrete `(CPU, peakMem)` sequential resource usage. -/
def ResourceCostMonoid : EffMonoid where
  carrier   := ResourceCost
  one       := ResourceCost.zero
  mul       := ResourceCost.seq
  one_mul   := ResourceCost.seq_zero_left
  mul_one   := ResourceCost.seq_zero_right
  mul_assoc := ResourceCost.seq_assoc

/-- Concrete CPU + Peak-Memory tracking monad (`WriterMonad ResourceCostMonoid`). -/
def ResourceM : CoreMonad := WriterMonad ResourceCostMonoid

/-! ### 4. Bilateral Asymptotic CPU + Peak-Memory Profile & Handler -/

/--
  Asymptotic bilateral specification for a family of computations indexed by `n : Nat`:
  - CPU time satisfies `Ω(cpuLo)` and `O(cpuHi)`
  - Peak memory satisfies `Ω(memLo)` and `O(memHi)`.
-/
structure AsympProfile where
  cpuLo : Nat → Nat
  cpuHi : Nat → Nat
  memLo : Nat → Nat
  memHi : Nat → Nat

namespace AsympProfile

/-- Neutral profile for pure computations (no effect calls). -/
def one : AsympProfile where
  cpuLo := fun _ => 0
  cpuHi := fun _ => 1
  memLo := fun _ => 0
  memHi := fun _ => 1

/--
  Sequential composition of asymptotic profiles (`P ;; Q`):
  - Both `cpuLo`/`cpuHi` combine via pointwise `max` (since `f + g ∈ Θ(max(f, g))`),
  - Both `memLo`/`memHi` combine via pointwise `max` (peak memory of sequential phases).
-/
def seq (a b : AsympProfile) : AsympProfile where
  cpuLo := fun n => max (a.cpuLo n) (b.cpuLo n)
  cpuHi := fun n => max (a.cpuHi n) (b.cpuHi n)
  memLo := fun n => max (a.memLo n) (b.memLo n)
  memHi := fun n => max (a.memHi n) (b.memHi n)

/-- Construct an `AsympProfile` directly from four symbolic `GrowthClass` tags. -/
def ofClasses (cpuLo cpuHi memLo memHi : GrowthClass) : AsympProfile where
  cpuLo := cpuLo.eval
  cpuHi := cpuHi.eval
  memLo := memLo.eval
  memHi := memHi.eval

theorem seq_assoc (a b c : AsympProfile) : seq (seq a b) c = seq a (seq b c) := by
  cases a; cases b; cases c
  simp only [seq, AsympProfile.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext n <;> exact Nat.max_assoc _ _ _

/--
  Asymptotic satisfaction predicate: for the parametric family `run : Nat → ResourceCost`,
  CPU time lies in `Ω(prof.cpuLo) ∩ O(prof.cpuHi)` and peak memory lies in
  `Ω(prof.memLo) ∩ O(prof.memHi)`.
-/
def Satisfies (run : Nat → ResourceCost) (prof : AsympProfile) : Prop :=
  IsBigOmega (fun n => (run n).cpuOps)  prof.cpuLo ∧
  IsBigO     (fun n => (run n).cpuOps)  prof.cpuHi ∧
  IsBigOmega (fun n => (run n).peakMem) prof.memLo ∧
  IsBigO     (fun n => (run n).peakMem) prof.memHi

theorem satisfies_zero_one : Satisfies (fun _ => ResourceCost.zero) AsympProfile.one := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨1, 0, Nat.zero_lt_one, fun _ _ => Nat.zero_le _⟩
  · exact ⟨1, 0, Nat.zero_lt_one, fun _ _ => by simp [ResourceCost.zero, AsympProfile.one]⟩
  · exact ⟨1, 0, Nat.zero_lt_one, fun _ _ => Nat.zero_le _⟩
  · exact ⟨1, 0, Nat.zero_lt_one, fun _ _ => by simp [ResourceCost.zero, AsympProfile.one]⟩

/-- Sequential composition theorem: CPU adds, peak memory takes `max`, preserving `Ω ∩ O`! -/
theorem satisfies_seq {r1 r2 : Nat → ResourceCost} {p1 p2 : AsympProfile}
    (h1 : Satisfies r1 p1) (h2 : Satisfies r2 p2) :
    Satisfies (fun n => ResourceCost.seq (r1 n) (r2 n)) (AsympProfile.seq p1 p2) := by
  rcases h1 with ⟨hc1l, hc1h, hm1l, hm1h⟩
  rcases h2 with ⟨hc2l, hc2h, hm2l, hm2h⟩
  exact ⟨isBigOmega_add hc1l hc2l, isBigO_add hc1h hc2h,
         isBigOmega_max hm1l hm2l, isBigO_max hm1h hm2h⟩

/-- Parallel / retained-memory composition theorem: both CPU and memory add, preserving `Ω ∩ O`! -/
theorem satisfies_par {r1 r2 : Nat → ResourceCost} {p1 p2 : AsympProfile}
    (h1 : Satisfies r1 p1) (h2 : Satisfies r2 p2) :
    Satisfies (fun n => ResourceCost.par (r1 n) (r2 n)) (AsympProfile.seq p1 p2) := by
  rcases h1 with ⟨hc1l, hc1h, hm1l, hm1h⟩
  rcases h2 with ⟨hc2l, hc2h, hm2l, hm2h⟩
  exact ⟨isBigOmega_add hc1l hc2l, isBigO_add hc1h hc2h,
         isBigOmega_add hm1l hm2l, isBigO_add hm1h hm2h⟩

end AsympProfile

/-- Symbolic asymptotic profile monoid (using `Option AsympProfile` so `none` is exact unit). -/
def AsympMonoid : EffMonoid where
  carrier := Option AsympProfile
  one     := none
  mul     := fun a b => match a, b with
    | none, x => x
    | x, none => x
    | some p1, some p2 => some (AsympProfile.seq p1 p2)
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by
    cases a <;> cases b <;> cases c <;> simp [AsympProfile.seq_assoc]

/-- Asymptotic CPU + Peak-Memory handler monad. -/
def AsympM : CoreMonad := WriterMonad AsympMonoid

/-- Unwrap `Option AsympProfile` to a concrete `AsympProfile`. -/
def unwrapProfile : Option AsympProfile → AsympProfile
  | none   => AsympProfile.one
  | some p => p

private theorem satisfies_opt_mul {r1 r2 : Nat → ResourceCost} {o1 o2 : Option AsympProfile}
    (h1 : AsympProfile.Satisfies r1 (unwrapProfile o1))
    (h2 : AsympProfile.Satisfies r2 (unwrapProfile o2))
    (hzero1 : o1 = none → ∀ n, r1 n = ResourceCost.zero)
    (hzero2 : o2 = none → ∀ n, r2 n = ResourceCost.zero) :
    AsympProfile.Satisfies (fun n => ResourceCost.seq (r1 n) (r2 n))
      (unwrapProfile (AsympMonoid.mul o1 o2)) := by
  cases o1 with
  | none =>
    have hz := hzero1 rfl
    have heq : (fun n => ResourceCost.seq (r1 n) (r2 n)) = r2 := by
      funext n; rw [hz n, ResourceCost.seq_zero_left]
    rw [heq]; exact h2
  | some p1 =>
    cases o2 with
    | none =>
      have hz := hzero2 rfl
      have heq : (fun n => ResourceCost.seq (r1 n) (r2 n)) = r1 := by
        funext n; rw [hz n, ResourceCost.seq_zero_right]
      rw [heq]; exact h1
    | some p2 =>
      exact AsympProfile.satisfies_seq h1 h2

/-! ### 5. Universal Asymptotic Handler Soundness & Time-Space Theorem -/

/--
  UNIVERSAL ASYMPTOTIC CPU & MEMORY HANDLER SOUNDNESS (`asymp_handler_sound`):
  Given ANY effect signature `Sig`, a size-indexed concrete execution family
  `hExec : Nat → FreeEff.Handler Sig ResourceM`, and a single plug-and-play
  asymptotic handler `hAsymp : FreeEff.Handler Sig AsympM` such that every
  primitive operation agrees on return values and satisfies its `(CPU, peakMem)`
  `[Ω, O]` profile, then for EVERY program `prog : FreeEff Sig α`:
    1. Every concrete execution returns the exact same mathematical value as `hAsymp`,
    2. The program's total CPU time lies in `Ω(cpuLo) ∩ O(cpuHi)`, AND
    3. The program's peak memory lies in `Ω(memLo) ∩ O(memHi)`!
-/
theorem asymp_handler_sound {Sig : EffectSig}
    (hExec  : Nat → FreeEff.Handler Sig ResourceM)
    (hAsymp : FreeEff.Handler Sig AsympM)
    (hOp    : ∀ op,
      (∀ n, (hExec n op).1 = (hAsymp op).1) ∧
      ((hAsymp op).2 = none → ∀ n, (hExec n op).2 = ResourceCost.zero) ∧
      AsympProfile.Satisfies (fun n => (hExec n op).2) (unwrapProfile (hAsymp op).2))
    {α : Type} (prog : FreeEff Sig α) :
    (∀ n, (FreeEff.eval (hExec n) prog).1 = (FreeEff.eval hAsymp prog).1) ∧
    ((FreeEff.eval hAsymp prog).2 = none → ∀ n, (FreeEff.eval (hExec n) prog).2 = ResourceCost.zero) ∧
    AsympProfile.Satisfies (fun n => (FreeEff.eval (hExec n) prog).2)
      (unwrapProfile (FreeEff.eval hAsymp prog).2) := by
  induction prog with
  | pure x =>
    exact ⟨fun _ => rfl, fun _ _ => rfl, AsympProfile.satisfies_zero_one⟩
  | call op k ih =>
    rcases hOp op with ⟨hValEq, hOpZero, hOpSat⟩
    rcases ha : hAsymp op with ⟨rA, mA⟩
    rw [ha] at hValEq hOpZero hOpSat
    dsimp only at hValEq hOpZero hOpSat
    rcases ih rA with ⟨ihVal, ihZero, ihSat⟩
    have hExecVal : ∀ n, (FreeEff.eval (hExec n) (FreeEff.call op k)).1 =
        (FreeEff.eval hAsymp (FreeEff.call op k)).1 := by
      intro n
      simp only [FreeEff.eval, ResourceM, AsympM, WriterMonad, ha]
      rw [hValEq n]
      exact ihVal n
    have hExecCost : ∀ n, (FreeEff.eval (hExec n) (FreeEff.call op k)).2 =
        ResourceCost.seq (hExec n op).2 (FreeEff.eval (hExec n) (k rA)).2 := by
      intro n
      simp only [FreeEff.eval, ResourceM, WriterMonad, ResourceCostMonoid]
      rw [hValEq n]
    have hAsympCost : (FreeEff.eval hAsymp (FreeEff.call op k)).2 =
        AsympMonoid.mul mA (FreeEff.eval hAsymp (k rA)).2 := by
      simp only [FreeEff.eval, AsympM, WriterMonad, ha]
    refine ⟨hExecVal, ?_, ?_⟩
    · intro hnone n
      rw [hExecCost n]
      rw [hAsympCost] at hnone
      cases mA with
      | none =>
        have h2none : (FreeEff.eval hAsymp (k rA)).2 = none := hnone
        rw [hOpZero rfl n, ihZero h2none n, ResourceCost.seq_zero_left]
      | some p1 =>
        cases hrem : (FreeEff.eval hAsymp (k rA)).2 with
        | none => simp [AsympMonoid, hrem] at hnone
        | some p2 => simp [AsympMonoid, hrem] at hnone
    · have hfun : (fun n => (FreeEff.eval (hExec n) (FreeEff.call op k)).2) =
          (fun n => ResourceCost.seq (hExec n op).2 (FreeEff.eval (hExec n) (k rA)).2) := by
        funext n; exact hExecCost n
      rw [hfun, hAsympCost]
      exact satisfies_opt_mul hOpSat ihSat hOpZero ihZero

/--
  UNIVERSAL TIME-SPACE INEQUALITY (`space_le_time_from_zero`):
  If every primitive operation allocates at most `K` memory units per CPU step
  (`peakMem ≤ K * cpuOps`), then for EVERY program `prog : FreeEff Sig α`
  executed under `hExec`, `peakMem(prog) ≤ K * cpuOps(prog)`.
  Corollary: `CPU ∈ O(f) ⟹ PeakMem ∈ O(f)` automatically!
-/
theorem space_le_time_from_zero {Sig : EffectSig} (K : Nat)
    (hExec : FreeEff.Handler Sig ResourceM)
    (hPrim : ∀ op, (hExec op).2.peakMem ≤ K * (hExec op).2.cpuOps)
    {α : Type} (prog : FreeEff Sig α) :
    (FreeEff.eval hExec prog).2.peakMem ≤ K * (FreeEff.eval hExec prog).2.cpuOps := by
  induction prog with
  | pure x =>
    simp [FreeEff.eval, ResourceM, WriterMonad, ResourceCostMonoid, ResourceCost.zero]
  | call op k ih =>
    simp only [FreeEff.eval, ResourceM, WriterMonad, ResourceCostMonoid, ResourceCost.seq]
    have h1 := hPrim op
    have h2 := ih (hExec op).1
    apply Nat.max_le.mpr
    constructor
    · exact Nat.le_trans h1 (Nat.mul_le_mul_left K (Nat.le_add_right _ _))
    · exact Nat.le_trans h2 (Nat.mul_le_mul_left K (Nat.le_add_left _ _))

/-- Corollary: any asymptotic CPU upper bound `O(f)` implies the same `O(f)` peak-memory bound. -/
theorem mem_isBigO_of_cpu_isBigO {Sig : EffectSig} (K : Nat) (hK : 0 < K)
    (hExec : Nat → FreeEff.Handler Sig ResourceM)
    (hPrim : ∀ n op, (hExec n op).2.peakMem ≤ K * (hExec n op).2.cpuOps)
    {α : Type} (prog : FreeEff Sig α) {f : Nat → Nat}
    (hCpu : IsBigO (fun n => (FreeEff.eval (hExec n) prog).2.cpuOps) f) :
    IsBigO (fun n => (FreeEff.eval (hExec n) prog).2.peakMem) f := by
  have hle : IsBigO (fun n => (FreeEff.eval (hExec n) prog).2.peakMem)
      (fun n => (FreeEff.eval (hExec n) prog).2.cpuOps) :=
    ⟨K, 0, hK, fun n _ => space_le_time_from_zero K (hExec n) (hPrim n) prog⟩
  exact isBigO_trans hle hCpu

/--
  STRICT TIME-SPACE SEPARATION WITNESS (`strict_time_space_separation`):
  Iterating a constant-space step `n` times (such as evaluating `Φ(Z_k)` in the
  constant-order wreath product `W_294`, or running a fixed-dimension Krasnoselskii-Mann
  solver) yields `CPU(n) = n ∈ Θ(n)` while `PeakMem(n) = 1 ∈ Θ(1)`.
-/
def iterStepCost (n : Nat) : ResourceCost :=
  match n with
  | 0     => ⟨1, 1⟩
  | k + 1 => ResourceCost.seq ⟨1, 1⟩ (iterStepCost k)

theorem iterStepCost_exact (n : Nat) : iterStepCost n = ⟨n + 1, 1⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [iterStepCost, ih, ResourceCost.seq, Nat.max_self]
    congr 1
    omega

/--
  LOOP / ITERATION ASYMPTOTIC LAW (`asymp_repeat_sound`):
  Sequentially repeating a single step with resource cost `step(n)` exactly `R(n) ≥ 1`
  times multiplies CPU time by `R(n)` (`Ω(R · cpuLo) ∩ O(R · cpuHi)`) while leaving
  PEAK MEMORY completely unchanged (`Ω(memLo) ∩ O(memHi)`).
-/
def repeatCost (step : ResourceCost) : Nat → ResourceCost
  | 0     => ResourceCost.zero
  | k + 1 => ResourceCost.seq step (repeatCost step k)

theorem repeatCost_exact (step : ResourceCost) (k : Nat) (hk : 0 < k) :
    repeatCost step k = ⟨k * step.cpuOps, step.peakMem⟩ := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [repeatCost, ResourceCost.seq, ResourceCost.zero]
    | succ m' =>
      have ihm := ih (Nat.succ_pos m')
      change ResourceCost.seq step (repeatCost step (m' + 1)) = _
      rw [ihm]
      simp only [ResourceCost.seq, Nat.max_self]
      congr 1
      rw [Nat.succ_mul (m' + 1) step.cpuOps, Nat.add_comm]

theorem asymp_repeat_sound {R : Nat → Nat} (hRpos : ∀ n, 0 < R n)
    {step : Nat → ResourceCost} {p : AsympProfile}
    (hStep : AsympProfile.Satisfies step p) :
    AsympProfile.Satisfies (fun n => repeatCost (step n) (R n))
      { cpuLo := fun n => R n * p.cpuLo n
      , cpuHi := fun n => R n * p.cpuHi n
      , memLo := p.memLo
      , memHi := p.memHi } := by
  rcases hStep with ⟨hcl, hch, hml, hmh⟩
  have hcpu : (fun n => (repeatCost (step n) (R n)).cpuOps) =
      (fun n => R n * (step n).cpuOps) := by
    funext n; rw [repeatCost_exact (step n) (R n) (hRpos n)]
  have hmem : (fun n => (repeatCost (step n) (R n)).peakMem) =
      (fun n => (step n).peakMem) := by
    funext n; rw [repeatCost_exact (step n) (R n) (hRpos n)]
  unfold AsympProfile.Satisfies
  rw [hcpu, hmem]
  exact ⟨isBigOmega_mul (isBigOmega_refl R) hcl,
         isBigO_mul (isBigO_refl R) hch,
         hml, hmh⟩

theorem strict_time_space_separation :
    AsympProfile.Satisfies iterStepCost
      (AsympProfile.ofClasses (GrowthClass.poly 1) (GrowthClass.poly 1)
                              GrowthClass.const GrowthClass.const) := by
  have hcpu : (fun n => (iterStepCost n).cpuOps) = GrowthClass.eval (GrowthClass.poly 1) := by
    funext n; rw [iterStepCost_exact]; simp [GrowthClass.poly, GrowthClass.eval]
  have hmem : (fun n => (iterStepCost n).peakMem) = GrowthClass.eval GrowthClass.const := by
    funext n; rw [iterStepCost_exact]; simp [GrowthClass.eval]
  unfold AsympProfile.Satisfies AsympProfile.ofClasses
  rw [hcpu, hmem]
  exact ⟨isBigOmega_refl _, isBigO_refl _, isBigOmega_refl _, isBigO_refl _⟩

end EffectiveHomology.AsymptoticHandler
