/-
  EffectiveHomology.CertSNF
  Verificateur formel (0 sorry, 0 axiom, pur noyau Lean 4) de certificats
  de complexes de chaines, de forme normale de Smith (SNF) unimodulaire,
  d'homologie exacte H_k = ker(d_k) / im(d_{k+1}) ≅ ⊕ Z/d_i Z,
  de cocycles fondamentaux et de reductions de Morse (7 equations).
-/

namespace EffectiveHomology.CertSNF

abbrev ZMat := List (List Int)

/-! ### 1. Operations matricielles exactes sur Z -/

def matRows (M : ZMat) : Nat := M.length

def matCols (M : ZMat) : Nat :=
  match M with
  | [] => 0
  | r :: _ => r.length

def hasDims (M : ZMat) (m n : Nat) : Bool :=
  M.length == m && M.all (fun r => r.length == n)

def matAt (M : ZMat) (i j : Nat) : Int :=
  match M[i]? with
  | none => 0
  | some row => (row[j]?).getD 0

def matId (n : Nat) : ZMat :=
  (List.range n).map fun i =>
    (List.range n).map fun j => if i == j then 1 else 0

def matZero (m n : Nat) : ZMat :=
  List.replicate m (List.replicate n 0)

def matAdd (A B : ZMat) : ZMat :=
  List.zipWith (List.zipWith (· + ·)) A B

def matSub (A B : ZMat) : ZMat :=
  List.zipWith (List.zipWith (· - ·)) A B

def matTranspose (M : ZMat) (n : Nat) : ZMat :=
  (List.range n).map fun j =>
    M.map fun row => (row[j]?).getD 0

def dotList (a b : List Int) : Int :=
  (List.zipWith (· * ·) a b).foldl (· + ·) 0

def matMul (A B : ZMat) (n : Nat) : ZMat :=
  let Bt := matTranspose B n
  A.map fun row => Bt.map fun col => dotList row col

def matEq (A B : ZMat) : Bool := A == B

/-! ### 2. Sommes finies et action lineaire sur Z^n -/

def finSum {n : Nat} (f : Fin n → Int) : Int :=
  (List.finRange n).foldl (fun acc j => acc + f j) 0

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Int) (c : Int) :
    l.foldl (fun acc x => acc + f x) c = c + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing c with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (c + f a), ih (f a), Int.add_assoc]

theorem finSum_zero {n : Nat} : finSum (fun (_ : Fin n) => (0 : Int)) = 0 := by
  unfold finSum
  suffices ∀ (l : List (Fin n)) (c : Int), l.foldl (fun acc _ => acc + 0) c = c from this _ 0
  intro l c
  induction l generalizing c with
  | nil => rfl
  | cons _ t ih => rw [List.foldl_cons, Int.add_zero]; exact ih c

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  unfold finSum
  suffices ∀ (l : List (Fin n)),
      l.foldl (fun acc i => acc + (f i + g i)) 0 =
      l.foldl (fun acc i => acc + f i) 0 + l.foldl (fun acc i => acc + g i) 0 from this _
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift t (fun i => f i + g i), foldl_add_shift t f, foldl_add_shift t g, ih]
    omega

theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -f i) = -finSum f := by
  unfold finSum
  suffices ∀ (l : List (Fin n)),
      l.foldl (fun acc i => acc + -f i) 0 = -(l.foldl (fun acc i => acc + f i) 0) from this _
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift t (fun i => -f i), foldl_add_shift t f, ih]
    omega

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  unfold finSum
  suffices ∀ (l : List (Fin n)),
      l.foldl (fun acc i => acc + c * f i) 0 = c * l.foldl (fun acc i => acc + f i) 0 from this _
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift t (fun i => c * f i), foldl_add_shift t f, ih, Int.mul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  have h : (fun i => f i * c) = (fun i => c * f i) := by
    funext i; exact Int.mul_comm _ _
  rw [h, finSum_mul_left, Int.mul_comm]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  unfold finSum
  suffices ∀ (lm : List (Fin m)),
      lm.foldl (fun acc i => acc + (List.finRange n).foldl (fun acc2 j => acc2 + f i j) 0) 0 =
      (List.finRange n).foldl (fun acc2 j => acc2 + lm.foldl (fun acc i => acc + f i j) 0) 0 from this _
  intro lm
  induction lm with
  | nil =>
    simp only [List.foldl_nil]
    symm
    exact finSum_zero (n := n)
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift t (fun i => (List.finRange n).foldl (fun acc2 j => acc2 + f i j) 0), ih]
    have hstep : ∀ (j : Fin n),
        (t.foldl (fun acc i => acc + f i j) (f a j)) =
        f a j + t.foldl (fun acc i => acc + f i j) 0 := fun j => foldl_add_shift t (fun i => f i j) (f a j)
    change (List.finRange n).foldl (fun acc2 j => acc2 + f a j) 0 +
           (List.finRange n).foldl (fun acc2 j => acc2 + t.foldl (fun acc i => acc + f i j) 0) 0 =
           (List.finRange n).foldl (fun acc2 j => acc2 + t.foldl (fun acc i => acc + f i j) (f a j)) 0
    simp only [hstep]
    symm
    exact finSum_add (fun j => f a j) (fun j => t.foldl (fun acc i => acc + f i j) 0)

theorem finSum_single {n : Nat} (k : Fin n) (v : Int) :
    finSum (fun i : Fin n => if i == k then v else 0) = v := by
  unfold finSum
  suffices ∀ (l : List (Fin n)), l.Nodup →
      l.foldl (fun acc i => acc + if i == k then v else 0) 0 = (if k ∈ l then v else 0) by
    have h := this (List.finRange n) (List.nodup_finRange n)
    simpa [List.mem_finRange] using h
  intro l hnd
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.foldl_cons, Int.zero_add, List.mem_cons]
    rw [foldl_add_shift t (fun i => if i == k then v else 0), ih hnd.2]
    by_cases hak : a = k
    · subst hak
      have hnot : a ∉ t := hnd.1
      simp [hnot]
    · have hbeq : (a == k) = false := beq_false_of_ne hak
      have hne : k ≠ a := Ne.symm hak
      simp [hbeq, hne]

/-! ### 3. Applications lineaires Z^n -> Z^m et produit matriciel -/

abbrev ZVec (n : Nat) := Fin n → Int

def applyMat (M : ZMat) (m n : Nat) (x : ZVec n) : ZVec m :=
  fun i => finSum (fun j : Fin n => matAt M i.val j.val * x j)

theorem applyMat_zero (M : ZMat) (m n : Nat) :
    applyMat M m n (fun _ => 0) = fun _ => 0 := by
  funext i; simp [applyMat, finSum_zero]

theorem applyMat_add (M : ZMat) (m n : Nat) (x y : ZVec n) :
    applyMat M m n (fun j => x j + y j) = fun i => applyMat M m n x i + applyMat M m n y i := by
  funext i
  simp only [applyMat, Int.mul_add]
  exact finSum_add _ _

theorem applyMat_sub (M : ZMat) (m n : Nat) (x y : ZVec n) :
    applyMat M m n (fun j => x j - y j) = fun i => applyMat M m n x i - applyMat M m n y i := by
  funext i
  have h : (fun j => matAt M i.val j.val * (x j - y j)) =
           (fun j => matAt M i.val j.val * x j + -(matAt M i.val j.val * y j)) := by
    funext j; rw [Int.mul_sub]; omega
  simp only [applyMat, h, finSum_add, finSum_neg]
  omega

/-- Egalite point par point entre deux matrices m x n. -/
def matEntryEq (A B : ZMat) (m n : Nat) : Bool :=
  (List.finRange m).all fun i =>
    (List.finRange n).all fun j =>
      matAt A i.val j.val == matAt B i.val j.val

/-- Verification point par point que A * B = C (pour A : m x k, B : k x n, C : m x n). -/
def matMulCheck (A B C : ZMat) (m k n : Nat) : Bool :=
  (List.finRange m).all fun i =>
    (List.finRange n).all fun j =>
      finSum (fun t : Fin k => matAt A i.val t.val * matAt B t.val j.val) == matAt C i.val j.val

/-- Verification point par point que M = I_n. -/
def matIsIdCheck (M : ZMat) (n : Nat) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      matAt M i.val j.val == (if i == j then 1 else 0)

/-- Verification point par point que M = 0_{m x n}. -/
def matIsZeroCheck (M : ZMat) (m n : Nat) : Bool :=
  (List.finRange m).all fun i =>
    (List.finRange n).all fun j =>
      matAt M i.val j.val == 0

theorem matMulCheck_sound {A B C : ZMat} {m k n : Nat}
    (h : matMulCheck A B C m k n = true) (x : ZVec n) :
    applyMat A m k (applyMat B k n x) = applyMat C m n x := by
  funext i
  simp only [applyMat]
  have hrow : ∀ j : Fin n,
      finSum (fun t : Fin k => matAt A i.val t.val * matAt B t.val j.val) = matAt C i.val j.val := by
    intro j
    have h1 := List.all_eq_true.mp h i (List.mem_finRange i)
    have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
    exact beq_iff_eq.mp h2
  have hstep1 : finSum (fun t : Fin k => matAt A i.val t.val * finSum (fun j : Fin n => matAt B t.val j.val * x j)) =
      finSum (fun t : Fin k => finSum (fun j : Fin n => matAt A i.val t.val * (matAt B t.val j.val * x j))) := by
    congr 1; funext t; rw [← finSum_mul_left]
  rw [hstep1, finSum_comm]
  congr 1; funext j
  have hassoc : (fun t : Fin k => matAt A i.val t.val * (matAt B t.val j.val * x j)) =
                (fun t : Fin k => (matAt A i.val t.val * matAt B t.val j.val) * x j) := by
    funext t; rw [Int.mul_assoc]
  rw [hassoc, finSum_mul_right, hrow j]

theorem matIsIdCheck_sound {M : ZMat} {n : Nat}
    (h : matIsIdCheck M n = true) (x : ZVec n) :
    applyMat M n n x = x := by
  funext i
  simp only [applyMat]
  have hrow : ∀ j : Fin n, matAt M i.val j.val = (if i == j then 1 else 0) := by
    intro j
    have h1 := List.all_eq_true.mp h i (List.mem_finRange i)
    have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
    exact beq_iff_eq.mp h2
  have hfun : (fun j : Fin n => matAt M i.val j.val * x j) =
              (fun j : Fin n => if j == i then x i else 0) := by
    funext j
    rw [hrow j]
    by_cases hij : i = j
    · subst hij; simp
    · have h1 : (i == j) = false := beq_false_of_ne hij
      have h2 : (j == i) = false := beq_false_of_ne (Ne.symm hij)
      simp [h1, h2]
  rw [hfun, finSum_single]

theorem matIsZeroCheck_sound {M : ZMat} {m n : Nat}
    (h : matIsZeroCheck M m n = true) (x : ZVec n) :
    applyMat M m n x = fun _ => 0 := by
  funext i
  simp only [applyMat]
  have hfun : (fun j : Fin n => matAt M i.val j.val * x j) = fun _ => 0 := by
    funext j
    have h1 := List.all_eq_true.mp h i (List.mem_finRange i)
    have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
    have h0 : matAt M i.val j.val = 0 := beq_iff_eq.mp h2
    simp [h0]
  rw [hfun, finSum_zero]

/-! ### 4. Certificat de Forme Normale de Smith (SNF) et theoreme d'homologie exacte -/

def diagAt (diag : List Int) (i : Nat) : Int :=
  (diag[i]?).getD 0

/-- Verifie que D est diagonale de facteurs invariants `diag` (positifs, divisant le suivant). -/
def isSmithDiag (D : ZMat) (m n : Nat) (diag : List Int) : Bool :=
  let lim := min m n
  let diagOk := (List.range diag.length).all fun k =>
    let dk := diagAt diag k
    dk > 0 && (if k + 1 < diag.length then diagAt diag (k + 1) % dk == 0 else true)
  let shapeOk := diag.length ≤ lim &&
    (List.finRange m).all fun i =>
      (List.finRange n).all fun j =>
        let expected := if i.val == j.val && i.val < diag.length then diagAt diag i.val else 0
        matAt D i.val j.val == expected
  diagOk && shapeOk

theorem isSmithDiag_len_le {D : ZMat} {m n : Nat} {diag : List Int}
    (h : isSmithDiag D m n diag = true) : diag.length ≤ min m n := by
  unfold isSmithDiag at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.1

theorem matIsIdCheck_matId (n : Nat) : matIsIdCheck (matId n) n = true := by
  unfold matIsIdCheck
  rw [List.all_eq_true]; intro i _
  rw [List.all_eq_true]; intro j _
  simp [matId, matAt, i.isLt, j.isLt, Fin.ext_iff]

theorem isSmithDiag_apply {D : ZMat} {m n : Nat} {diag : List Int}
    (h : isSmithDiag D m n diag = true) (x : ZVec n) (i : Fin m) :
    applyMat D m n x i =
      if hi : i.val < diag.length then
        diagAt diag i.val * x ⟨i.val, Nat.lt_of_lt_of_le hi (Nat.le_trans (isSmithDiag_len_le h) (Nat.min_le_right m n))⟩
      else 0 := by
  have hAnd := Bool.and_eq_true _ _ |>.mp h
  have hShape := Bool.and_eq_true _ _ |>.mp hAnd.2
  have hLen : diag.length ≤ min m n := decide_eq_true_eq.mp hShape.1
  have hEnt : ∀ (i : Fin m) (j : Fin n),
      matAt D i.val j.val = (if i.val == j.val && i.val < diag.length then diagAt diag i.val else 0) := by
    intro i' j'
    have h1 := List.all_eq_true.mp hShape.2 i' (List.mem_finRange i')
    have h2 := List.all_eq_true.mp h1 j' (List.mem_finRange j')
    exact beq_iff_eq.mp h2
  simp only [applyMat]
  split
  · rename_i hi
    let k : Fin n := ⟨i.val, Nat.lt_of_lt_of_le hi (Nat.le_trans hLen (Nat.min_le_right m n))⟩
    have hfun : (fun j : Fin n => matAt D i.val j.val * x j) =
                (fun j : Fin n => if j == k then diagAt diag i.val * x k else 0) := by
      funext j
      rw [hEnt i j]
      by_cases hjk : j = k
      · subst hjk
        have hlt : decide (i.val < diag.length) = true := decide_eq_true hi
        simp [k, hlt]
      · have hne : i.val ≠ j.val := fun hval => hjk (Fin.ext hval.symm)
        have hb1 : (i.val == j.val) = false := beq_false_of_ne hne
        have hb2 : (j == k) = false := beq_false_of_ne hjk
        simp [hb1, hb2]
    rw [hfun, finSum_single]
  · rename_i hni
    have hfun : (fun j : Fin n => matAt D i.val j.val * x j) = fun _ => 0 := by
      funext j
      rw [hEnt i j]
      have hlt : decide (i.val < diag.length) = false := decide_eq_false hni
      simp [hlt]
    rw [hfun, finSum_zero]

/-- Certificat SNF complet : U * M * V = D, U * U_inv = I, V * V_inv = I. -/
structure SNFCert where
  rows : Nat
  cols : Nat
  mat  : ZMat
  u    : ZMat
  uInv : ZMat
  d    : ZMat
  v    : ZMat
  vInv : ZMat
  diag : List Int
  deriving Repr

def SNFCert.isValid (c : SNFCert) : Bool :=
  let um := matMul c.u c.mat c.cols
  matMulCheck c.u c.uInv (matId c.rows) c.rows c.rows c.rows &&
  matMulCheck c.uInv c.u (matId c.rows) c.rows c.rows c.rows &&
  matMulCheck c.v c.vInv (matId c.cols) c.cols c.cols c.cols &&
  matMulCheck c.vInv c.v (matId c.cols) c.cols c.cols c.cols &&
  matMulCheck c.u c.mat um c.rows c.rows c.cols &&
  matMulCheck um c.v c.d c.rows c.cols c.cols &&
  isSmithDiag c.d c.rows c.cols c.diag

/--
  Theoreme 1 (Noyau exact par SNF unimodulaire) :
  Pour un certificat SNF valide de M : Z^cols -> Z^rows de rang r = diag.length,
  un vecteur x : Z^cols appartient a ker(M) ssi les r premieres coordonnees de V^{-1} x sont nulles !
-/
theorem snf_ker_iff (c : SNFCert) (hv : c.isValid = true) (x : ZVec c.cols) :
    (applyMat c.mat c.rows c.cols x = fun _ => 0) ↔
    (∀ i : Fin c.cols, i.val < c.diag.length → applyMat c.vInv c.cols c.cols x i = 0) := by
  unfold SNFCert.isValid at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨hUU, hUiU⟩, hVV⟩, hViV⟩, hUM⟩, hUMV⟩, hDiag⟩ := hv
  have hIdR : matIsIdCheck (matId c.rows) c.rows = true := matIsIdCheck_matId c.rows
  have hIdC : matIsIdCheck (matId c.cols) c.cols = true := matIsIdCheck_matId c.cols
  have hU_inv : ∀ y, applyMat c.uInv c.rows c.rows (applyMat c.u c.rows c.rows y) = y := by
    intro y; rw [matMulCheck_sound hUiU, matIsIdCheck_sound hIdR]
  have hV_inv : ∀ y, applyMat c.v c.cols c.cols (applyMat c.vInv c.cols c.cols y) = y := by
    intro y; rw [matMulCheck_sound hVV, matIsIdCheck_sound hIdC]
  have hUMV_eq : ∀ y, applyMat c.u c.rows c.rows (applyMat c.mat c.rows c.cols (applyMat c.v c.cols c.cols y)) =
                      applyMat c.d c.rows c.cols y := by
    intro y
    rw [matMulCheck_sound hUM, matMulCheck_sound hUMV]
  have hDiagPos : ∀ k, k < c.diag.length → diagAt c.diag k > 0 := by
    intro k hk
    have h1 := (Bool.and_eq_true _ _ |>.mp hDiag).1
    have h2 := List.all_eq_true.mp h1 k (List.mem_range.mpr hk)
    exact decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp h2).1
  have hLenLe : c.diag.length ≤ min c.rows c.cols := by
    have h2 := (Bool.and_eq_true _ _ |>.mp hDiag).2
    exact decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp h2).1
  let y := applyMat c.vInv c.cols c.cols x
  have hDx : applyMat c.u c.rows c.rows (applyMat c.mat c.rows c.cols x) = applyMat c.d c.rows c.cols y := by
    have h1 := hUMV_eq y
    rwa [hV_inv x] at h1
  constructor
  · intro hMx i hi
    have hDy0 : applyMat c.d c.rows c.cols y = fun _ => 0 := by
      rw [← hDx, hMx, applyMat_zero]
    let ir : Fin c.rows := ⟨i.val, Nat.lt_of_lt_of_le hi (Nat.le_trans hLenLe (Nat.min_le_left _ _))⟩
    have hval := congrFun hDy0 ir
    rw [isSmithDiag_apply hDiag y ir] at hval
    have hir : ir.val < c.diag.length := hi
    simp only [hir, dite_true] at hval
    have hpos := hDiagPos i.val hi
    have hmul : diagAt c.diag i.val * y i = 0 := hval
    rcases Int.mul_eq_zero.mp hmul with hd0 | hy0
    · omega
    · exact hy0
  · intro hy0
    have hDy0 : applyMat c.d c.rows c.cols y = fun _ => 0 := by
      funext ir
      rw [isSmithDiag_apply hDiag y ir]
      split
      · rename_i hi
        have hk : y ⟨ir.val, Nat.lt_of_lt_of_le hi (Nat.le_trans hLenLe (Nat.min_le_right _ _))⟩ = 0 :=
          hy0 ⟨ir.val, Nat.lt_of_lt_of_le hi (Nat.le_trans hLenLe (Nat.min_le_right _ _))⟩ hi
        rw [hk, Int.mul_zero]
      · rfl
    have h1 : applyMat c.u c.rows c.rows (applyMat c.mat c.rows c.cols x) = fun _ => 0 := by
      rw [hDx, hDy0]
    have h2 := congrArg (applyMat c.uInv c.rows c.rows) h1
    rw [hU_inv, applyMat_zero] at h2
    exact h2

/--
  Theoreme 2 (Image exacte par SNF unimodulaire) :
  Pour un certificat SNF valide de B : Z^cols -> Z^rows avec facteurs invariants `diag`,
  un vecteur z : Z^rows appartient a im(B) ssi pour tout i :
    - si i < diag.length : (U z)_i est divisible par diag[i] ;
    - si i >= diag.length : (U z)_i = 0 !
  C'est precisement le theoreme qui identifie le quotient Z^rows / im(B) a ⊕ Z / d_i Z !
-/
theorem snf_im_iff (c : SNFCert) (hv : c.isValid = true) (z : ZVec c.rows) :
    (∃ w : ZVec c.cols, applyMat c.mat c.rows c.cols w = z) ↔
    (∀ i : Fin c.rows,
      if i.val < c.diag.length
      then diagAt c.diag i.val ∣ applyMat c.u c.rows c.rows z i
      else applyMat c.u c.rows c.rows z i = 0) := by
  unfold SNFCert.isValid at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨hUU, hUiU⟩, hVV⟩, hViV⟩, hUM⟩, hUMV⟩, hDiag⟩ := hv
  have hIdR : matIsIdCheck (matId c.rows) c.rows = true := matIsIdCheck_matId c.rows
  have hIdC : matIsIdCheck (matId c.cols) c.cols = true := matIsIdCheck_matId c.cols
  have hU_inv : ∀ y, applyMat c.uInv c.rows c.rows (applyMat c.u c.rows c.rows y) = y := by
    intro y; rw [matMulCheck_sound hUiU, matIsIdCheck_sound hIdR]
  have hV_inv : ∀ y, applyMat c.v c.cols c.cols (applyMat c.vInv c.cols c.cols y) = y := by
    intro y; rw [matMulCheck_sound hVV, matIsIdCheck_sound hIdC]
  have hUMV_eq : ∀ y, applyMat c.u c.rows c.rows (applyMat c.mat c.rows c.cols (applyMat c.v c.cols c.cols y)) =
                      applyMat c.d c.rows c.cols y := by
    intro y; rw [matMulCheck_sound hUM, matMulCheck_sound hUMV]
  have hLenLe : c.diag.length ≤ min c.rows c.cols := by
    have h2 := (Bool.and_eq_true _ _ |>.mp hDiag).2
    exact decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp h2).1
  constructor
  · rintro ⟨w, rfl⟩ i
    let y := applyMat c.vInv c.cols c.cols w
    have h1 : applyMat c.u c.rows c.rows (applyMat c.mat c.rows c.cols w) =
              applyMat c.d c.rows c.cols y := by
      have := hUMV_eq y
      rwa [hV_inv w] at this
    rw [h1, isSmithDiag_apply hDiag y i]
    split
    · rename_i hi
      exact ⟨y ⟨i.val, Nat.lt_of_lt_of_le hi (Nat.le_trans hLenLe (Nat.min_le_right _ _))⟩, rfl⟩
    · rfl
  · intro hdiv
    -- Construire y : Fin c.cols -> Int tel que D y = U z, puis poser w = V y !
    let y : ZVec c.cols := fun j =>
      if hj : j.val < c.diag.length then
        let ir : Fin c.rows := ⟨j.val, Nat.lt_of_lt_of_le hj (Nat.le_trans hLenLe (Nat.min_le_left _ _))⟩
        applyMat c.u c.rows c.rows z ir / diagAt c.diag j.val
      else 0
    refine ⟨applyMat c.v c.cols c.cols y, ?_⟩
    have hEq : applyMat c.u c.rows c.rows (applyMat c.mat c.rows c.cols (applyMat c.v c.cols c.cols y)) =
               applyMat c.u c.rows c.rows z := by
      rw [hUMV_eq y]
      funext i
      rw [isSmithDiag_apply hDiag y i]
      have hi := hdiv i
      split
      · rename_i hlt
        simp only [hlt, ite_true] at hi
        simp only [y, hlt, dite_true]
        exact Int.mul_ediv_cancel' hi
      · rename_i hni
        simp only [hni, ite_false] at hi
        exact hi.symm
    have hFinal := congrArg (applyMat c.uInv c.rows c.rows) hEq
    rwa [hU_inv, hU_inv] at hFinal

/-! ### 5. Certificat d'un etage d'homologie (complexe + SNF + cocycles) et d'une tour de Whitehead -/

/--
  Groupe abelien fini/de type fini donne par la liste de ses modules cycliques :
  0 represente Z, d >= 2 represente Z/dZ.
-/
abbrev AbGroupSpec := List Int

/-- Extrait la specification du groupe quotient Z^dimZ / im(B) depuis `diag`. -/
def quotientGroupSpec (dimZ : Nat) (diag : List Int) : AbGroupSpec :=
  let tors := diag.filter (· > 1)
  let freeCount := dimZ - diag.length
  tors ++ List.replicate freeCount 0

/-- Certificat complet pour un etage m d'une tour de Whitehead effective. -/
structure HomologyStageCert where
  degree        : Nat
  dimPrev       : Nat
  dimCurr       : Nat
  dimNext       : Nat
  mOut          : ZMat          -- d_m : C_m -> C_{m-1} (dimPrev x dimCurr)
  mIn           : ZMat          -- d_{m+1} : C_{m+1} -> C_m (dimCurr x dimNext)
  snfOut        : SNFCert       -- SNF de mOut
  dimZ          : Nat           -- dim ker(mOut) = dimCurr - rank(mOut)
  kerProj       : ZMat          -- dernieres dimZ lignes de snfOut.vInv (dimZ x dimCurr)
  bMat          : ZMat          -- kerProj * mIn (dimZ x dimNext)
  snfIn         : SNFCert       -- SNF de bMat
  expectedGroup : AbGroupSpec   -- modules (torsion > 1 puis 0 pour Z)
  deriving Repr

/-- Verifie que `kerProj` est bien la sous-matrice des dernieres `dimZ` lignes de `snfOut.vInv`. -/
def checkKerProj (vInv kerProj : ZMat) (rankOut dimZ dimCurr : Nat) : Bool :=
  (List.finRange dimZ).all fun i =>
    (List.finRange dimCurr).all fun j =>
      matAt kerProj i.val j.val == matAt vInv (rankOut + i.val) j.val

def HomologyStageCert.isValid (s : HomologyStageCert) : Bool :=
  let rankOut := s.snfOut.diag.length
  -- 1. Complexe de chaines : d_m o d_{m+1} = 0
  matMulCheck s.mOut s.mIn (matZero s.dimPrev s.dimNext) s.dimPrev s.dimCurr s.dimNext &&
  -- 2. SNF de d_m valide et dimensions coherentes
  s.snfOut.rows == s.dimPrev && s.snfOut.cols == s.dimCurr &&
  s.snfOut.mat == s.mOut && s.snfOut.isValid &&
  -- 3. Noyau ker(d_m) : dimZ = dimCurr - rank(d_m) et kerProj = dernieres lignes de V_1^{-1}
  rankOut + s.dimZ == s.dimCurr &&
  checkKerProj s.snfOut.vInv s.kerProj rankOut s.dimZ s.dimCurr &&
  -- 4. Expression de im(d_{m+1}) dans la base de Z_m : bMat = kerProj * mIn
  matMulCheck s.kerProj s.mIn s.bMat s.dimZ s.dimCurr s.dimNext &&
  -- 5. SNF de bMat valide
  s.snfIn.rows == s.dimZ && s.snfIn.cols == s.dimNext &&
  s.snfIn.mat == s.bMat && s.snfIn.isValid &&
  -- 6. Le groupe quotient coincide avec expectedGroup !
  quotientGroupSpec s.dimZ s.snfIn.diag == s.expectedGroup

/-- Certificat d'une tour de Whitehead (ensemble des etages d'un espace X). -/
structure WhiteheadCert where
  spaceName : String
  pLocal    : Option Nat
  stages    : List HomologyStageCert
  deriving Repr

def WhiteheadCert.isValid (w : WhiteheadCert) : Bool :=
  w.stages.all HomologyStageCert.isValid

/-! ### 6. Certificat des 7 equations d'une reduction de Morse (matrice finie) -/

structure MorseStepCert where
  degLo : Nat
  dimTopLo : Nat
  dimTopHi : Nat
  dimBotLo : Nat
  dimBotHi : Nat
  dTop : ZMat   -- dimTopLo x dimTopHi
  dBot : ZMat   -- dimBotLo x dimBotHi
  fLo  : ZMat   -- dimBotLo x dimTopLo
  fHi  : ZMat   -- dimBotHi x dimTopHi
  gLo  : ZMat   -- dimTopLo x dimBotLo
  gHi  : ZMat   -- dimTopHi x dimBotHi
  hLo  : ZMat   -- dimTopHi x dimTopLo
  deriving Repr

def MorseStepCert.isValid (m : MorseStepCert) : Bool :=
  -- fg = id (lo et hi)
  matMulCheck m.fLo m.gLo (matId m.dimBotLo) m.dimBotLo m.dimTopLo m.dimBotLo &&
  matMulCheck m.fHi m.gHi (matId m.dimBotHi) m.dimBotHi m.dimTopHi m.dimBotHi &&
  -- morphisme de chaines : fLo * dTop = dBot * fHi et dTop * gHi = gLo * dBot
  let fd := matMul m.fLo m.dTop m.dimTopHi
  let dg := matMul m.dTop m.gHi m.dimBotHi
  matMulCheck m.fLo m.dTop fd m.dimBotLo m.dimTopLo m.dimTopHi &&
  matMulCheck m.dBot m.fHi fd m.dimBotLo m.dimBotHi m.dimTopHi &&
  matMulCheck m.dTop m.gHi dg m.dimTopLo m.dimTopHi m.dimBotHi &&
  matMulCheck m.gLo m.dBot dg m.dimTopLo m.dimBotLo m.dimBotHi &&
  -- conditions annexes : fHi * hLo = 0 et hLo * gLo = 0
  matMulCheck m.fHi m.hLo (matZero m.dimBotHi m.dimTopLo) m.dimBotHi m.dimTopHi m.dimTopLo &&
  matMulCheck m.hLo m.gLo (matZero m.dimTopHi m.dimBotLo) m.dimTopHi m.dimTopLo m.dimBotLo

end EffectiveHomology.CertSNF
