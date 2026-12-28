/-
  EffectiveHomology.ChainAlgebra
  Theoremes d'assemblage formels (0 sorry, 0 axiom, pur noyau Lean 4) :
  1. `stageCert_homology_sound` : tout `HomologyStageCert` valide certifie
     l'isomorphisme exact ker(d_m) / im(d_{m+1}) ≅ ⊕ Z / d_i Z (surjectivite + noyau exact).
  2. `MorseFullCert` : les 7 equations completes d'une reduction matricielle (y compris
     l'homotopie dh + hd = I - gf et hh = 0) et la preuve `morseFullCert_homology_iso`
     qu'elle induit un isomorphisme exact en homologie H_q(C_top) ≅ H_q(C_bot).
-/
import EffectiveHomology.CertSNF

namespace EffectiveHomology.ChainAlgebra

open EffectiveHomology.CertSNF

/-! ### 1. Theoreme d'isomorphisme exact pour HomologyStageCert -/

/--
  Etant donne un vecteur de coordonnees `c : ZVec dimZ` dans la base de ker(mOut),
  le prolonge par 0 sur les `rankOut` premieres coordonnees puis applique V_1 :
  cela produit un vecteur x dans ker(mOut) tel que kerProj * x = c !
-/
def padKer (rankOut dimZ dimCurr : Nat) (hsum : rankOut + dimZ = dimCurr)
    (c : ZVec dimZ) : ZVec dimCurr :=
  fun i =>
    if hi : rankOut ≤ i.val then
      c ⟨i.val - rankOut, by omega⟩
    else 0

theorem checkKerProj_sound {vInv kerProj : ZMat} {rankOut dimZ dimCurr : Nat}
    (h : checkKerProj vInv kerProj rankOut dimZ dimCurr = true) (x : ZVec dimCurr) (i : Fin dimZ)
    (hsum : rankOut + dimZ = dimCurr) :
    applyMat kerProj dimZ dimCurr x i =
    applyMat vInv dimCurr dimCurr x ⟨rankOut + i.val, by omega⟩ := by
  simp only [applyMat]
  congr 1; funext j
  have h1 := List.all_eq_true.mp h i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  rw [beq_iff_eq.mp h2]

/--
  Theoreme principal de certification SNF :
  Si `s : HomologyStageCert` verifie `s.isValid = true`, alors :
  (1) d_m o d_{m+1} = 0 (complexe de chaines valide) ;
  (2) Le morphisme P(x) = U_2 * kerProj * x : Z^{dimCurr} -> Z^{dimZ} est additif ;
  (3) P est SURJECTIF de ker(d_m) sur Z^{dimZ} ;
  (4) Pour tout cycle x ∈ ker(d_m), x ∈ im(d_{m+1}) ssi pour tout i :
        - si i < diag.length : diag[i] ∣ P(x)_i
        - sinon              : P(x)_i = 0.
  Par le premier theoreme d'isomorphisme, H_m(C_*) = ker(d_m)/im(d_{m+1}) ≅ ⊕ Z/d_i Z !
-/
theorem stageCert_homology_sound (s : HomologyStageCert) (hv : s.isValid = true) :
    let P : ZVec s.dimCurr → ZVec s.dimZ :=
      fun x => applyMat s.snfIn.u s.dimZ s.dimZ (applyMat s.kerProj s.dimZ s.dimCurr x)
    -- (1) d_m o d_{m+1} = 0
    (∀ w : ZVec s.dimNext,
      applyMat s.mOut s.dimPrev s.dimCurr (applyMat s.mIn s.dimCurr s.dimNext w) = fun _ => 0) ∧
    -- (2) P est un homomorphisme de groupes abeliens
    (∀ x y : ZVec s.dimCurr, P (fun j => x j + y j) = fun i => P x i + P y i) ∧
    -- (3) P restreint a ker(d_m) est surjectif sur Z^{dimZ}
    (∀ y : ZVec s.dimZ, ∃ x : ZVec s.dimCurr,
      applyMat s.mOut s.dimPrev s.dimCurr x = (fun _ => 0) ∧ P x = y) ∧
    -- (4) Pour tout cycle x ∈ ker(d_m), x ∈ im(d_{m+1}) ssi P(x) appartient au reseau diag * Z^{dimZ}
    (∀ x : ZVec s.dimCurr,
      applyMat s.mOut s.dimPrev s.dimCurr x = (fun _ => 0) →
      ((∃ w : ZVec s.dimNext, applyMat s.mIn s.dimCurr s.dimNext w = x) ↔
       (∀ i : Fin s.dimZ,
          if i.val < s.snfIn.diag.length
          then diagAt s.snfIn.diag i.val ∣ P x i
          else P x i = 0))) := by
  intro P
  unfold HomologyStageCert.isValid at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hComp, hOutR⟩, hOutC⟩, hOutM⟩, hOutValid⟩, hSum⟩, hKerProj⟩, hBMat⟩, hInR⟩, hInC⟩, hInM⟩, hInValid⟩, _⟩ := hv
  -- Utilitaires sur snfOut et snfIn
  have hOutV_inv : ∀ y, applyMat s.snfOut.vInv s.dimCurr s.dimCurr (applyMat s.snfOut.v s.dimCurr s.dimCurr y) = y := by
    have hV := hOutValid
    unfold SNFCert.isValid at hV
    simp only [Bool.and_eq_true] at hV
    have hViV := hV.1.1.1.2
    rw [hOutC] at hViV
    intro y
    rw [matMulCheck_sound hViV, matIsIdCheck_sound (matIsIdCheck_matId s.dimCurr)]
  have hOutV_invR : ∀ y, applyMat s.snfOut.v s.dimCurr s.dimCurr (applyMat s.snfOut.vInv s.dimCurr s.dimCurr y) = y := by
    have hV := hOutValid
    unfold SNFCert.isValid at hV
    simp only [Bool.and_eq_true] at hV
    have hVV := hV.1.1.1.1.2
    rw [hOutC] at hVV
    intro y
    rw [matMulCheck_sound hVV, matIsIdCheck_sound (matIsIdCheck_matId s.dimCurr)]
  have hInU_inv : ∀ y, applyMat s.snfIn.u s.dimZ s.dimZ (applyMat s.snfIn.uInv s.dimZ s.dimZ y) = y := by
    have hU := hInValid
    unfold SNFCert.isValid at hU
    simp only [Bool.and_eq_true] at hU
    have hUU := hU.1.1.1.1.1.1
    rw [hInR] at hUU
    intro y
    rw [matMulCheck_sound hUU, matIsIdCheck_sound (matIsIdCheck_matId s.dimZ)]
  have hZeroCheck : matIsZeroCheck (matZero s.dimPrev s.dimNext) s.dimPrev s.dimNext = true := by
    unfold matIsZeroCheck
    rw [List.all_eq_true]; intro i _
    rw [List.all_eq_true]; intro j _
    simp [matZero, matAt, i.isLt, j.isLt]
  have hCompZero : ∀ w, applyMat s.mOut s.dimPrev s.dimCurr (applyMat s.mIn s.dimCurr s.dimNext w) = fun _ => 0 := by
    intro w
    rw [matMulCheck_sound hComp, matIsZeroCheck_sound hZeroCheck]
  -- Lien exact entre ker(mOut) et snfOut
  have hKerIff : ∀ x : ZVec s.dimCurr,
      (applyMat s.mOut s.dimPrev s.dimCurr x = fun _ => 0) ↔
      (∀ i : Fin s.dimCurr, i.val < s.snfOut.diag.length → applyMat s.snfOut.vInv s.dimCurr s.dimCurr x i = 0) := by
    intro x
    have h := snf_ker_iff s.snfOut hOutValid
    rw [hOutR, hOutC, hOutM] at h
    exact h x
  -- Lien exact entre im(bMat) et snfIn
  have hImIff : ∀ z : ZVec s.dimZ,
      (∃ w : ZVec s.dimNext, applyMat s.bMat s.dimZ s.dimNext w = z) ↔
      (∀ i : Fin s.dimZ,
        if i.val < s.snfIn.diag.length
        then diagAt s.snfIn.diag i.val ∣ applyMat s.snfIn.u s.dimZ s.dimZ z i
        else applyMat s.snfIn.u s.dimZ s.dimZ z i = 0) := by
    intro z
    have h := snf_im_iff s.snfIn hInValid
    rw [hInR, hInC, hInM] at h
    exact h z
  refine ⟨hCompZero, ?_, ?_, ?_⟩
  · -- (2) Additivite de P
    intro x y
    simp only [P, applyMat_add]
  · -- (3) Surjectivite de P sur ker(d_m)
    intro y
    let c := applyMat s.snfIn.uInv s.dimZ s.dimZ y
    let x := applyMat s.snfOut.v s.dimCurr s.dimCurr (padKer s.snfOut.diag.length s.dimZ s.dimCurr hSum c)
    refine ⟨x, ?_, ?_⟩
    · rw [hKerIff]
      intro i hi
      simp only [x, hOutV_inv, padKer]
      have hnot : ¬(s.snfOut.diag.length ≤ i.val) := by omega
      simp [hnot]
    · have hKP : applyMat s.kerProj s.dimZ s.dimCurr x = c := by
        funext i
        rw [checkKerProj_sound hKerProj x i hSum]
        simp only [x, hOutV_inv, padKer]
        have hle : s.snfOut.diag.length ≤ s.snfOut.diag.length + i.val := Nat.le_add_right _ _
        simp only [hle, dite_true]
        congr 1; apply Fin.ext; dsimp; omega
      simp only [P, hKP, c, hInU_inv]
  · -- (4) Caracterisation exacte de im(d_{m+1}) dans ker(d_m)
    intro x hMx
    rw [← hImIff (applyMat s.kerProj s.dimZ s.dimCurr x)]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨w, ?_⟩
      rw [← matMulCheck_sound hBMat]
    · rintro ⟨w, hBw⟩
      refine ⟨w, ?_⟩
      -- Montrer que mIn w = x en passant par V_1^{-1} (les deux sont dans ker(mOut) et ont meme kerProj !)
      have hMw : applyMat s.mOut s.dimPrev s.dimCurr (applyMat s.mIn s.dimCurr s.dimNext w) = fun _ => 0 :=
        hCompZero w
      have hVeq : applyMat s.snfOut.vInv s.dimCurr s.dimCurr (applyMat s.mIn s.dimCurr s.dimNext w) =
                  applyMat s.snfOut.vInv s.dimCurr s.dimCurr x := by
        funext j
        by_cases hj : j.val < s.snfOut.diag.length
        · rw [(hKerIff _).mp hMw j hj, (hKerIff _).mp hMx j hj]
        · let i : Fin s.dimZ := ⟨j.val - s.snfOut.diag.length, by omega⟩
          have hj_eq : (⟨s.snfOut.diag.length + i.val, by omega⟩ : Fin s.dimCurr) = j := by
            apply Fin.ext; simp only [i]; omega
          rw [← hj_eq, ← checkKerProj_sound hKerProj _ i hSum, ← checkKerProj_sound hKerProj x i hSum]
          rw [matMulCheck_sound hBMat, hBw]
      have hFinal := congrArg (applyMat s.snfOut.v s.dimCurr s.dimCurr) hVeq
      rwa [hOutV_invR, hOutV_invR] at hFinal

/-! ### 2. Certificat complet des 7 equations d'une reduction de Morse et isomorphisme homologique -/

/--
  Certificat complet des 7 equations d'une reduction (f, g, h) autour du degre q :
    Top : C_{q+1} --dTopHi--> C_q --dTopLo--> C_{q-1}
    Bot : B_{q+1} --dBotHi--> B_q --dBotLo--> B_{q-1}
    f = (fPrev, fCurr, fNext), g = (gPrev, gCurr, gNext), h = (hPrev : C_{q-1}->C_q, hCurr : C_q->C_{q+1})
  Verifie : fg = id, fd = d_bot f, dg = g d_bot, dh + hd = id - gf, fh = 0, hg = 0, hh = 0 !
-/
structure MorseFullCert where
  dimTopPrev : Nat
  dimTopCurr : Nat
  dimTopNext : Nat
  dimBotPrev : Nat
  dimBotCurr : Nat
  dimBotNext : Nat
  dTopLo     : ZMat -- dimTopPrev x dimTopCurr
  dTopHi     : ZMat -- dimTopCurr x dimTopNext
  dBotLo     : ZMat -- dimBotPrev x dimBotCurr
  dBotHi     : ZMat -- dimBotCurr x dimBotNext
  fPrev      : ZMat -- dimBotPrev x dimTopPrev
  fCurr      : ZMat -- dimBotCurr x dimTopCurr
  fNext      : ZMat -- dimBotNext x dimTopNext
  gPrev      : ZMat -- dimTopPrev x dimBotPrev
  gCurr      : ZMat -- dimTopCurr x dimBotCurr
  gNext      : ZMat -- dimTopNext x dimBotNext
  hPrev      : ZMat -- dimTopCurr x dimTopPrev
  hCurr      : ZMat -- dimTopNext x dimTopCurr
  deriving Repr

/-- Verification point par point que A*B + C*D = I - E*F (pour l'homotopie dh + hd = I - gf). -/
def matHomotopyCheck (dHi hCurr hPrev dLo gCurr fCurr : ZMat)
    (nCurr nNext nPrev nBot : Nat) : Bool :=
  (List.finRange nCurr).all fun i =>
    (List.finRange nCurr).all fun j =>
      let dh := finSum (fun t : Fin nNext => matAt dHi i.val t.val * matAt hCurr t.val j.val)
      let hd := finSum (fun t : Fin nPrev => matAt hPrev i.val t.val * matAt dLo t.val j.val)
      let gf := finSum (fun t : Fin nBot  => matAt gCurr i.val t.val * matAt fCurr t.val j.val)
      let idVal : Int := if i == j then 1 else 0
      (dh + hd) == (idVal - gf)

theorem matHomotopyCheck_sound {dHi hCurr hPrev dLo gCurr fCurr : ZMat}
    {nCurr nNext nPrev nBot : Nat}
    (h : matHomotopyCheck dHi hCurr hPrev dLo gCurr fCurr nCurr nNext nPrev nBot = true)
    (x : ZVec nCurr) :
    (fun i => applyMat dHi nCurr nNext (applyMat hCurr nNext nCurr x) i +
              applyMat hPrev nCurr nPrev (applyMat dLo nPrev nCurr x) i) =
    (fun i => x i - applyMat gCurr nCurr nBot (applyMat fCurr nBot nCurr x) i) := by
  funext i
  -- Developper chaque composition via finSum_comm
  have hcomp : ∀ (A B : ZMat) (m k n : Nat) (v : ZVec n) (r : Fin m),
      applyMat A m k (applyMat B k n v) r =
      finSum (fun j : Fin n => finSum (fun t : Fin k => matAt A r.val t.val * matAt B t.val j.val) * v j) := by
    intro A B m k n v r
    simp only [applyMat]
    have h1 : finSum (fun t : Fin k => matAt A r.val t.val * finSum (fun j : Fin n => matAt B t.val j.val * v j)) =
              finSum (fun t : Fin k => finSum (fun j : Fin n => matAt A r.val t.val * (matAt B t.val j.val * v j))) := by
      congr 1; funext t; rw [← finSum_mul_left]
    rw [h1, finSum_comm]
    congr 1; funext j
    have h2 : (fun t : Fin k => matAt A r.val t.val * (matAt B t.val j.val * v j)) =
              (fun t : Fin k => (matAt A r.val t.val * matAt B t.val j.val) * v j) := by
      funext t; rw [Int.mul_assoc]
    rw [h2, finSum_mul_right]
  rw [hcomp dHi hCurr nCurr nNext nCurr x i,
      hcomp hPrev dLo nCurr nPrev nCurr x i,
      hcomp gCurr fCurr nCurr nBot nCurr x i,
      ← finSum_add]
  have hrow : ∀ j : Fin nCurr,
      finSum (fun t : Fin nNext => matAt dHi i.val t.val * matAt hCurr t.val j.val) * x j +
      finSum (fun t : Fin nPrev => matAt hPrev i.val t.val * matAt dLo t.val j.val) * x j =
      (if j == i then x i else 0) +
      -(finSum (fun t : Fin nBot => matAt gCurr i.val t.val * matAt fCurr t.val j.val) * x j) := by
    intro j
    have h1 := List.all_eq_true.mp h i (List.mem_finRange i)
    have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
    have heq := beq_iff_eq.mp h2
    have hmul : (finSum (fun t : Fin nNext => matAt dHi i.val t.val * matAt hCurr t.val j.val) +
                 finSum (fun t : Fin nPrev => matAt hPrev i.val t.val * matAt dLo t.val j.val)) * x j =
                ((if i == j then (1 : Int) else 0) -
                 finSum (fun t : Fin nBot => matAt gCurr i.val t.val * matAt fCurr t.val j.val)) * x j :=
      congrArg (· * x j) heq
    rw [Int.add_mul, Int.sub_mul] at hmul
    rw [hmul]
    by_cases hij : i = j
    · subst hij; simp; omega
    · have hb1 : (i == j) = false := beq_false_of_ne hij
      have hb2 : (j == i) = false := beq_false_of_ne (Ne.symm hij)
      simp [hb1, hb2]
  have hfun : (fun j : Fin nCurr =>
      finSum (fun t : Fin nNext => matAt dHi i.val t.val * matAt hCurr t.val j.val) * x j +
      finSum (fun t : Fin nPrev => matAt hPrev i.val t.val * matAt dLo t.val j.val) * x j) =
      (fun j : Fin nCurr =>
      (if j == i then x i else 0) +
      -(finSum (fun t : Fin nBot => matAt gCurr i.val t.val * matAt fCurr t.val j.val) * x j)) :=
    funext hrow
  rw [hfun, finSum_add, finSum_single, finSum_neg]
  omega

def MorseFullCert.isValid (m : MorseFullCert) : Bool :=
  let fdLo := matMul m.fPrev m.dTopLo m.dimTopCurr
  let fdHi := matMul m.fCurr m.dTopHi m.dimTopNext
  let dgLo := matMul m.dTopLo m.gCurr m.dimBotCurr
  let dgHi := matMul m.dTopHi m.gNext m.dimBotNext
  -- 1. fg = id en degre q
  matMulCheck m.fCurr m.gCurr (matId m.dimBotCurr) m.dimBotCurr m.dimTopCurr m.dimBotCurr &&
  -- 2. Morphisme de chaines f : fPrev * dTopLo = dBotLo * fCurr et fCurr * dTopHi = dBotHi * fNext
  matMulCheck m.fPrev m.dTopLo fdLo m.dimBotPrev m.dimTopPrev m.dimTopCurr &&
  matMulCheck m.dBotLo m.fCurr fdLo m.dimBotPrev m.dimBotCurr m.dimTopCurr &&
  matMulCheck m.fCurr m.dTopHi fdHi m.dimBotCurr m.dimTopCurr m.dimTopNext &&
  matMulCheck m.dBotHi m.fNext fdHi m.dimBotCurr m.dimBotNext m.dimTopNext &&
  -- 3. Morphisme de chaines g : dTopLo * gCurr = gPrev * dBotLo et dTopHi * gNext = gCurr * dBotHi
  matMulCheck m.dTopLo m.gCurr dgLo m.dimTopPrev m.dimTopCurr m.dimBotCurr &&
  matMulCheck m.gPrev m.dBotLo dgLo m.dimTopPrev m.dimBotPrev m.dimBotCurr &&
  matMulCheck m.dTopHi m.gNext dgHi m.dimTopCurr m.dimTopNext m.dimBotNext &&
  matMulCheck m.gCurr m.dBotHi dgHi m.dimTopCurr m.dimBotCurr m.dimBotNext &&
  -- 4. Homotopie : dTopHi * hCurr + hPrev * dTopLo = I - gCurr * fCurr
  matHomotopyCheck m.dTopHi m.hCurr m.hPrev m.dTopLo m.gCurr m.fCurr
    m.dimTopCurr m.dimTopNext m.dimTopPrev m.dimBotCurr &&
  -- 5. Conditions annexes : fNext * hCurr = 0, hCurr * gCurr = 0, hCurr * hPrev = 0
  matMulCheck m.fNext m.hCurr (matZero m.dimBotNext m.dimTopCurr) m.dimBotNext m.dimTopNext m.dimTopCurr &&
  matMulCheck m.hCurr m.gCurr (matZero m.dimTopNext m.dimBotCurr) m.dimTopNext m.dimTopCurr m.dimBotCurr &&
  matMulCheck m.hCurr m.hPrev (matZero m.dimTopNext m.dimTopPrev) m.dimTopNext m.dimTopCurr m.dimTopPrev

/--
  Theoreme 3 (Isomorphisme homologique d'une reduction de Morse certifiee) :
  Si `m.isValid = true`, alors fCurr et gCurr induisent un isomorphisme exact
  H_q(C_top) ≅ H_q(C_bot) :
  (1) f preserve cycles et bords ;
  (2) g preserve cycles et bords ;
  (3) f o g = id sur les cycles de C_bot ;
  (4) Pour tout cycle x ∈ ker(dTopLo), x - g(f(x)) = dTopHi(hCurr x) ∈ im(dTopHi) !
-/
theorem morseFullCert_homology_iso (m : MorseFullCert) (hv : m.isValid = true) :
    let f  := applyMat m.fCurr m.dimBotCurr m.dimTopCurr
    let g  := applyMat m.gCurr m.dimTopCurr m.dimBotCurr
    let dT := applyMat m.dTopLo m.dimTopPrev m.dimTopCurr
    let dB := applyMat m.dBotLo m.dimBotPrev m.dimBotCurr
    let bT := applyMat m.dTopHi m.dimTopCurr m.dimTopNext
    let bB := applyMat m.dBotHi m.dimBotCurr m.dimBotNext
    -- (1) f preserve cycles et bords
    (∀ x, dT x = (fun _ => 0) → dB (f x) = (fun _ => 0)) ∧
    (∀ w, f (bT w) = bB (applyMat m.fNext m.dimBotNext m.dimTopNext w)) ∧
    -- (2) g preserve cycles et bords
    (∀ y, dB y = (fun _ => 0) → dT (g y) = (fun _ => 0)) ∧
    (∀ w, g (bB w) = bT (applyMat m.gNext m.dimTopNext m.dimBotNext w)) ∧
    -- (3) f o g = id
    (∀ y, f (g y) = y) ∧
    -- (4) Sur tout cycle x, x - g(f(x)) est un bord explicite bT(hCurr x) !
    (∀ x, dT x = (fun _ => 0) →
      (fun i => x i - g (f x) i) = bT (applyMat m.hCurr m.dimTopNext m.dimTopCurr x)) := by
  intro f g dT dB bT bB
  unfold MorseFullCert.isValid at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFG, hFD1⟩, hFD2⟩, hFB1⟩, hFB2⟩, hDG1⟩, hDG2⟩, hGB1⟩, hGB2⟩, hHom⟩, _⟩, _⟩, _⟩ := hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only [f, dT, dB] at hx ⊢
    have h1 := matMulCheck_sound hFD1 x
    have h2 := matMulCheck_sound hFD2 x
    rw [h2, ← h1, hx, applyMat_zero]
  · intro w
    dsimp only [f, bT, bB]
    rw [matMulCheck_sound hFB1, ← matMulCheck_sound hFB2]
  · intro y hy
    dsimp only [g, dT, dB] at hy ⊢
    have h1 := matMulCheck_sound hDG1 y
    have h2 := matMulCheck_sound hDG2 y
    rw [h1, ← h2, hy, applyMat_zero]
  · intro w
    dsimp only [g, bT, bB]
    rw [matMulCheck_sound hGB2, ← matMulCheck_sound hGB1]
  · intro y
    dsimp only [f, g]
    rw [matMulCheck_sound hFG, matIsIdCheck_sound (matIsIdCheck_matId m.dimBotCurr)]
  · intro x hx
    have hh := matHomotopyCheck_sound hHom x
    funext i
    have hhi := congrFun hh i
    have h0 : applyMat m.hPrev m.dimTopCurr m.dimTopPrev (dT x) i = 0 := by
      rw [hx, applyMat_zero]
    change x i - g (f x) i = bT (applyMat m.hCurr m.dimTopNext m.dimTopCurr x) i
    change bT (applyMat m.hCurr m.dimTopNext m.dimTopCurr x) i +
           applyMat m.hPrev m.dimTopCurr m.dimTopPrev (dT x) i = x i - g (f x) i at hhi
    rw [h0, Int.add_zero] at hhi
    exact hhi.symm

end EffectiveHomology.ChainAlgebra
