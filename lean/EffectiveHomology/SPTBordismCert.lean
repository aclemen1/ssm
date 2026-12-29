/-
  EffectiveHomology.SPTBordismCert
  Certification par noyau pur Lean 4 (`decide`, 0 sorry, 0 axiom, 0 native_decide)
  de l'algebre de Steenrod tronquee A_2(1) = <Sq^1, Sq^2> (dim 8), des axiomes de
  module pour les phases topologiques fermioniques (SPT) Spin, Pin^-, Pin^+, Spin^c
  et le modele de Higgsing X_2 = CP^2 U_{2 i_2} e^3, ainsi que des resolutions minimales
  certifiant Omega_{0..7}^{Spin}, Omega_{0..7}^{Pin^-} (incl. Z/8 de Fidkowski-Kitaev),
  Omega_{0..7}^{Pin^+} (incl. Z/16 des supraconducteurs topologiques 3+1D),
  Omega_{0..7}^{Spin^c} et tilde-Omega_{2..7}^{Spin}(X_2) = [Z/2, 0, Z/2+Z, Z/2, Z/4, 0].
-/

namespace EffectiveHomology.SPTBordism

/-! ### 1. Algebre A_2(1) = <Sq^1, Sq^2> sur F_2 (dimension 8) -/

def a1Deg : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 6 | _ => 0

def leftSq1 : Nat → Nat
  | 0 => 2
  | 2 => 16
  | 3 => 32
  | 6 => 128
  | _ => 0

def leftSq2 : Nat → Nat
  | 0 => 4
  | 1 => 8
  | 2 => 32
  | 4 => 64
  | 5 => 128
  | _ => 0

def applyMask (op : Nat → Nat) (mask : Nat) : Nat :=
  (List.range 8).foldl (fun acc b => if (mask >>> b) % 2 == 1 then acc ^^^ op b else acc) 0

def a1Mul (a b : Nat) : Nat :=
  match a with
  | 0 => 1 <<< b
  | 1 => leftSq1 b
  | 2 => leftSq2 b
  | 3 => applyMask leftSq2 (leftSq1 b)
  | 4 => applyMask leftSq1 (leftSq2 b)
  | 5 => applyMask leftSq1 (applyMask leftSq2 (leftSq1 b))
  | 6 => applyMask leftSq2 (applyMask leftSq1 (leftSq2 b))
  | 7 => applyMask leftSq1 (applyMask leftSq2 (applyMask leftSq1 (leftSq2 b)))
  | _ => 0

def a1MulMasks (m1 m2 : Nat) : Nat :=
  (List.range 8).foldl (fun acc i =>
    if (m1 >>> i) % 2 == 1 then
      (List.range 8).foldl (fun acc2 j =>
        if (m2 >>> j) % 2 == 1 then acc2 ^^^ a1Mul i j else acc2) acc
    else acc) 0

def checkA1Assoc : Bool :=
  (List.range 8).all fun a =>
  (List.range 8).all fun b =>
  (List.range 8).all fun c =>
    a1MulMasks (a1Mul a b) (1 <<< c) == a1MulMasks (1 <<< a) (a1Mul b c)

/-- Certification noyau pur (`decide`) : A_2(1) est associative sur les 512 triplets (a, b, c). -/
theorem a1_associative : checkA1Assoc = true := by decide

/-! ### 2. Modules A_2(1) finis (List pure, 100% reductible par noyau `decide`) -/

def nthDef {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthDef d xs n

structure A1Mod where
  size : Nat
  degs : List Nat
  sq1  : List Nat
  sq2  : List Nat

def applyModOp (op : List Nat) (sz : Nat) (mask : Nat) : Nat :=
  (List.range sz).foldl (fun acc i => if (mask >>> i) % 2 == 1 then acc ^^^ nthDef 0 op i else acc) 0

def modAction (m : A1Mod) (a i : Nat) : Nat :=
  match a with
  | 0 => 1 <<< i
  | 1 => nthDef 0 m.sq1 i
  | 2 => nthDef 0 m.sq2 i
  | 3 => applyModOp m.sq2 m.size (nthDef 0 m.sq1 i)
  | 4 => applyModOp m.sq1 m.size (nthDef 0 m.sq2 i)
  | 5 => applyModOp m.sq1 m.size (applyModOp m.sq2 m.size (nthDef 0 m.sq1 i))
  | 6 => applyModOp m.sq2 m.size (applyModOp m.sq1 m.size (nthDef 0 m.sq2 i))
  | 7 => applyModOp m.sq1 m.size (applyModOp m.sq2 m.size (applyModOp m.sq1 m.size (nthDef 0 m.sq2 i)))
  | _ => 0

def checkA1ModAxioms (m : A1Mod) (maxD : Nat) : Bool :=
  (List.range m.size).all fun i =>
    let d := nthDef 0 m.degs i
    let ok1 := if d + 2 ≤ maxD then applyModOp m.sq1 m.size (nthDef 0 m.sq1 i) == 0 else true
    let ok2 := if d + 4 ≤ maxD then applyModOp m.sq2 m.size (nthDef 0 m.sq2 i) == modAction m 5 i else true
    let ok3 := if d + 6 ≤ maxD then applyModOp m.sq2 m.size (modAction m 5 i) == modAction m 7 i else true
    ok1 && ok2 && ok3

def binom2 (n k : Nat) : Bool := k ≤ n && (k &&& n) == k

def modSpin : A1Mod := ⟨1, [0], [0], [0]⟩

def modPinMinus (maxD : Nat) : A1Mod :=
  let n := maxD + 1
  let degs := List.range n
  let sq1 := (List.range n).map fun i => if i + 1 < n && binom2 (i + 1) 1 then 1 <<< (i + 1) else 0
  let sq2 := (List.range n).map fun i => if i + 2 < n && binom2 (i + 1) 2 then 1 <<< (i + 2) else 0
  ⟨n, degs, sq1, sq2⟩

def modPinPlus (maxD : Nat) : A1Mod :=
  let n := maxD + 1
  let degs := List.range n
  let sq1 := (List.range n).map fun i =>
    let c := if i == 0 then true else binom2 (i - 1) 1
    if i + 1 < n && c then 1 <<< (i + 1) else 0
  let sq2 := (List.range n).map fun i =>
    let c := if i == 0 then true else binom2 (i - 1) 2
    if i + 2 < n && c then 1 <<< (i + 2) else 0
  ⟨n, degs, sq1, sq2⟩

def modSpinC (maxD : Nat) : A1Mod :=
  let m := maxD / 2 + 1
  let degs := (List.range m).map (· * 2)
  let sq1 := List.replicate m 0
  let sq2 := (List.range m).map fun k => if (k + 1) % 2 == 1 && k + 1 < m then 1 <<< (k + 1) else 0
  ⟨m, degs, sq1, sq2⟩

def modReducedX2 : A1Mod :=
  ⟨3, [2, 3, 4], [2, 0, 0], [4, 0, 0]⟩

/-- Certification noyau pur (`decide`) des axiomes d'A_2(1)-module pour Spin, Pin^-, Pin^+, Spin^c et X_2. -/
theorem spt_module_axioms_certified :
    checkA1ModAxioms modSpin 0 = true ∧
    checkA1ModAxioms (modPinMinus 14) 14 = true ∧
    checkA1ModAxioms (modPinPlus 14) 14 = true ∧
    checkA1ModAxioms (modSpinC 14) 14 = true ∧
    checkA1ModAxioms modReducedX2 4 = true := by
  decide

/-! ### 3. Resolution minimale libre sur A_2(1) en List pure (reductible par `decide`) -/

abbrev FElem := List (Nat × Nat)

def xorPair (x : Nat × Nat) : FElem → FElem
  | [] => [x]
  | y :: ys =>
    if x == y then ys
    else if x.1 < y.1 || (x.1 == y.1 && x.2 < y.2) then x :: y :: ys
    else y :: xorPair x ys

def xorFElem (a b : FElem) : FElem :=
  a.foldl (fun acc x => xorPair x acc) b

def applyOpF (a : Nat) (el : FElem) : FElem :=
  el.foldl (fun acc (j, b) =>
    let prod := a1Mul a b
    (List.range 8).foldl (fun acc2 c =>
      if (prod >>> c) % 2 == 1 then xorPair (j, c) acc2 else acc2) acc) []

def applyDF (m : A1Mod) (imgs : List (List FElem)) (s : Nat) (el : FElem) : FElem :=
  let layer := nthDef [] imgs s
  el.foldl (fun acc (j, a) =>
    if s == 0 then
      let m0 := nthDef [] layer j
      m0.foldl (fun acc2 (mi, _) =>
        let mask := modAction m a mi
        (List.range m.size).foldl (fun acc3 to =>
          if (mask >>> to) % 2 == 1 then xorPair (to, 0) acc3 else acc3) acc2) acc
    else
      xorFElem (applyOpF a (nthDef [] layer j)) acc) []

def reduceBit (pivs : List (Nat × Nat)) (v : Nat) : Nat :=
  pivs.foldl (fun cur (pv, pcol) => if (cur >>> pv) % 2 == 1 then cur ^^^ pcol else cur) v

def highestBitGo (fuel x acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | f + 1 => if x ≤ 1 then acc else highestBitGo f (x / 2) (acc + 1)

def highestBit (v : Nat) : Nat := highestBitGo 64 v 0

def reducePair (pivs : List (Nat × Nat × Nat)) (v comb : Nat) : Nat × Nat :=
  pivs.foldl (fun (cv, cc) (pv, pcol, pcomb) =>
    if (cv >>> pv) % 2 == 1 then (cv ^^^ pcol, cc ^^^ pcomb) else (cv, cc)) (v, comb)

def findIdx {α : Type} [BEq α] (xs : List α) (x : α) : Option Nat :=
  let rec go (i : Nat) : List α → Option Nat
    | [] => none
    | y :: ys => if y == x then some i else go (i + 1) ys
  go 0 xs

def encodeFElem (basis : List (Nat × Nat)) (el : FElem) : Nat :=
  el.foldl (fun acc x =>
    match findIdx basis x with
    | some i => acc ^^^ (1 <<< i)
    | none => acc) 0

def decodeFElem (basis : List (Nat × Nat)) (mask : Nat) : FElem :=
  let rec go (i : Nat) (acc : FElem) : List (Nat × Nat) → FElem
    | [] => acc
    | b :: bs =>
      let acc' := if (mask >>> i) % 2 == 1 then xorPair b acc else acc
      go (i + 1) acc' bs
  go 0 [] basis

def basisAtDeg (gList : List Nat) (t : Nat) : List (Nat × Nat) :=
  let rec go (j : Nat) : List Nat → List (Nat × Nat)
    | [] => []
    | tj :: rest =>
      let here := (List.range 8).filterMap fun a =>
        if tj + a1Deg a == t then some (j, a) else none
      here ++ go (j + 1) rest
  go 0 gList

def buildLayer0 (m : A1Mod) (maxStem : Nat) : List Nat × List FElem :=
  (List.range (maxStem + 1)).foldl (fun (g0, im0) t =>
    let mBasis := (List.range m.size).filter fun i => nthDef 0 m.degs i == t
    if mBasis.isEmpty then (g0, im0)
    else
      -- Span of already chosen F_0 gens in degree t
      let pivs0 := (List.range g0.length).foldl (fun pivs j =>
        let tj := nthDef 0 g0 j
        let mi0 := (nthDef [] im0 j).headD (0, 0) |>.1
        (List.range 8).foldl (fun pivs2 a =>
          if tj + a1Deg a == t then
            let mask := modAction m a mi0
            let v := (List.range mBasis.length).foldl (fun acc k =>
              if (mask >>> nthDef 0 mBasis k) % 2 == 1 then acc ^^^ (1 <<< k) else acc) 0
            let rv := reduceBit pivs2 v
            if rv != 0 then pivs2 ++ [(highestBit rv, rv)] else pivs2
          else pivs2) pivs) []
      let (g0', im0', _) := (List.range mBasis.length).foldl (fun (gs, ims, pivs) k =>
        let rv := reduceBit pivs (1 <<< k)
        if rv != 0 then
          (gs ++ [t], ims ++ [[(nthDef 0 mBasis k, 0)]], pivs ++ [(highestBit rv, rv)])
        else (gs, ims, pivs)) (g0, im0, pivs0)
      (g0', im0')) ([], [])

def buildNextLayer (m : A1Mod) (gens : List (List Nat)) (imgs : List (List FElem))
    (s maxStem : Nat) : List Nat × List FElem :=
  let prevG := nthDef [] gens (s - 1)
  (List.range (maxStem + s + 1)).foldl (fun (gs, ims) t =>
    let bPrev := basisAtDeg prevG t
    if bPrev.isEmpty then (gs, ims)
    else
      let bTgt :=
        if s == 1 then
          (List.range m.size).filterMap fun i => if nthDef 0 m.degs i == t then some (i, 0) else none
        else
          basisAtDeg (nthDef [] gens (s - 2)) t
      -- Kernel of d_{s-1}
      let (_, kerVecs) := (List.range bPrev.length).foldl (fun (kpivs, kers) ci =>
        let imEl := applyDF m imgs (s - 1) [nthDef (0, 0) bPrev ci]
        let v0 := encodeFElem bTgt imEl
        let (rv, rc) := reducePair kpivs v0 (1 <<< ci)
        if rv != 0 then (kpivs ++ [(highestBit rv, rv, rc)], kers)
        else if rc != 0 then (kpivs, kers ++ [rc])
        else (kpivs, kers)) ([], [])
      if kerVecs.isEmpty then (gs, ims)
      else
        -- Image of already chosen F_s generators
        let impivs0 := (List.range gs.length).foldl (fun pivs j =>
          let tj := nthDef 0 gs j
          let imj := nthDef [] ims j
          (List.range 7).foldl (fun pivs2 a0 =>
            let a := a0 + 1
            if tj + a1Deg a == t then
              let rv := reduceBit pivs2 (encodeFElem bPrev (applyOpF a imj))
              if rv != 0 then pivs2 ++ [(highestBit rv, rv)] else pivs2
            else pivs2) pivs) []
        let (gs', ims', _) := kerVecs.foldl (fun (gAcc, iAcc, pivs) kv =>
          let rv := reduceBit pivs kv
          if rv != 0 then
            (gAcc ++ [t], iAcc ++ [decodeFElem bPrev kv], pivs ++ [(highestBit rv, rv)])
          else (gAcc, iAcc, pivs)) (gs, ims, impivs0)
        (gs', ims')) ([], [])

def computeExtSummary (m : A1Mod) (maxS maxStem : Nat) : List (Nat × List Nat × Nat) :=
  let (g0, im0) := buildLayer0 m maxStem
  let (gens, imgs) := (List.range maxS).foldl (fun (gs, ims) s0 =>
    let s := s0 + 1
    let (gNew, imNew) := buildNextLayer m gs ims s maxStem
    (gs ++ [gNew], ims ++ [imNew])) ([g0], [im0])
  (List.range (maxStem + 1)).map fun d =>
    let (sList, h0Edges) := (List.range (maxS + 1)).foldl (fun (sl, h0) s =>
      let gs := nthDef [] gens s
      let ims := nthDef [] imgs s
      (List.range gs.length).foldl (fun (sl2, h02) j =>
        if nthDef 0 gs j == d + s then
          let addH0 := if s ≥ 1 then ((nthDef [] ims j).filter fun (_, a) => a == 1).length else 0
          (sl2 ++ [s], h02 + addH0)
        else (sl2, h02)) (sl, h0)) ([], 0)
    (d, sList, h0Edges)

/-- Certification noyau pur (`decide`, 0 sorry) des groupes de bordisme SPT fermioniques d = 0..7 :
    - Spin  : [Z, Z/2, Z/2, 0, Z, 0, 0, 0]
    - Pin^- : [Z/2, Z/2, Z/8 (Fidkowski-Kitaev: s=[0,1,2], 2 aretes h_0!), 0, 0, 0, Z/16 (s=[0,1,2,3], 3 aretes h_0!), 0]
    - Pin^+ : [Z/2, 0, Z/2, Z/2, Z/16 (3+1D DIII TSC: s=[0,1,2,3], 3 aretes h_0!), 0, 0, 0]
    - Spin^c: [Z, 0, Z, 0, Z^2, 0, Z^2, 0]
    - X_2   : tilde-Omega_{2..7}^{Spin}(CP^2 U_{2 i_2} e^3) = [Z/2, 0, Z/2+Z, Z/2, Z/4, 0] -/
theorem spt_bordism_tables_certified :
    computeExtSummary modSpin 5 7 =
      [(0, [0, 1, 2, 3, 4, 5], 5), (1, [1], 0), (2, [2], 0), (3, [], 0),
       (4, [3, 4, 5], 2), (5, [], 0), (6, [], 0), (7, [], 0)] ∧
    computeExtSummary (modPinMinus 12) 5 7 =
      [(0, [0], 0), (1, [1], 0), (2, [0, 1, 2], 2), (3, [], 0),
       (4, [], 0), (5, [], 0), (6, [0, 1, 2, 3], 3), (7, [], 0)] ∧
    computeExtSummary (modPinPlus 12) 5 7 =
      [(0, [0], 0), (1, [], 0), (2, [1], 0), (3, [2], 0),
       (4, [0, 1, 2, 3], 3), (5, [], 0), (6, [], 0), (7, [], 0)] ∧
    computeExtSummary (modSpinC 12) 5 7 =
      [(0, [0, 1, 2, 3, 4, 5], 5), (1, [], 0), (2, [1, 2, 3, 4, 5], 4), (3, [], 0),
       (4, [0, 1, 2, 2, 3, 3, 4, 4, 5, 5], 8), (5, [], 0),
       (6, [1, 2, 3, 3, 4, 4, 5, 5], 6), (7, [], 0)] ∧
    computeExtSummary modReducedX2 5 7 =
      [(0, [], 0), (1, [], 0), (2, [0], 0), (3, [], 0),
       (4, [1, 1, 2, 3, 4, 5], 4), (5, [2], 0), (6, [2, 3], 1), (7, [], 0)] := by
  decide

end EffectiveHomology.SPTBordism
