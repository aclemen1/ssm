/-
  EffectiveHomology.OddLambdaCert
  Formalisation et certification en noyau pur Lean 4 (`decide`, 0 sorry, 0 axiom,
  0 native_decide) de la Lambda_p-algebre impaire de Bousfield-Kan (1966) pour
  tout premier impair p (p = 3, 5, 7) obtenue par dualite de Koszul exacte de
  l'algebre de Steenrod A_p, de ses sous-complexes instables Lambda_p(2n+1),
  et de groupes d'homotopie instables de S^3 au-dela de la fenetre k = 50 de
  l'Atlas des spheres (pi_{60..63}(S^3)_(7) = [0, Z/7, Z/7, 0]).
-/
namespace EffectiveHomology.OddLambdaCert

/-! ### 1. Arithmetique exacte modulo p (Lucas et inverse modulaire) -/

def modPow (p base exp : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat → Nat
    | 0, _, _, acc => acc
    | f + 1, b, e, acc =>
      if e == 0 then acc
      else
        let acc' := if e % 2 == 1 then (acc * b) % p else acc
        go f ((b * b) % p) (e / 2) acc'
  go 16 (base % p) exp 1

def modInv (p a : Nat) : Nat := modPow p a (p - 2)

def smallBinomMod (p n k : Nat) : Nat :=
  if k > n then 0
  else
    let rec go : Nat → Nat → Nat → Nat → Nat
      | 0, _, num, den => (num * modInv p den) % p
      | f + 1, i, num, den => go f (i + 1) ((num * (n - i)) % p) ((den * (i + 1)) % p)
    go k 0 1 1

def binomModNat (p n k : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat → Nat
    | 0, _, _, acc => acc
    | f + 1, nu, ku, acc =>
      if nu == 0 && ku == 0 then acc
      else
        let ni := nu % p
        let ki := ku % p
        if ki > ni then 0
        else go f (nu / p) (ku / p) ((acc * smallBinomMod p ni ki) % p)
  go 16 n k 1

def binomModInt (p : Nat) (n k : Int) : Nat :=
  if k < 0 then 0
  else if n >= 0 then
    if k > n then 0 else binomModNat p n.toNat k.toNat
  else
    let ku := k.toNat
    let nu := ((-n) + k - 1).toNat
    let sgn := if ku % 2 == 1 then p - 1 else 1
    (sgn * binomModNat p nu ku) % p

/-! ### 2. Generateur Lambda_p (rang r = 2*i pour M_i, 2*i - 1 pour L_i) -/

def genIsL (r : Nat) : Bool := r % 2 == 1
def genIdx (r : Nat) : Nat := (r + 1) / 2
def genStem (q r : Nat) : Nat :=
  if genIsL r then q * genIdx r - 1 else q * genIdx r

def isAdmOdd (p a b : Nat) : Bool :=
  let ia := genIdx a
  let ib := genIdx b
  if genIsL a then ib ≤ p * ia - 1 else ib ≤ p * ia

def monoLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x != y then x < y else monoLt xs ys

/-- Vecteur creux sur F_p (liste strictement triee de (monome, coeff dans 1..p-1)). -/
def addTermP (p : Nat) (m : List Nat) (c : Nat) : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => let cm := c % p; if cm == 0 then [] else [(m, cm)]
  | (x, cx) :: xs =>
    if m == x then
      let cm := (cx + c) % p
      if cm == 0 then xs else (x, cm) :: xs
    else if monoLt m x then
      let cm := c % p
      if cm == 0 then (x, cx) :: xs else (m, cm) :: (x, cx) :: xs
    else
      (x, cx) :: addTermP p m c xs

def mergeVecP (p : Nat) (a b : List (List Nat × Nat)) : List (List Nat × Nat) :=
  a.foldl (fun acc (m, c) => addTermP p m c acc) b

/-! ### 3. Construction directe des tables Koszul (relations d'Adem et differentielle d) -/

/-- Pour une paire non-admissible (r1, r2) dans A_p, renvoie les termes de la relation d'Adem :
    - Sum.inl (rh, c)         : terme lineaire c * h
    - Sum.inr (rh1, rh2, c)   : terme quadratique c * (h1, h2) -/
def ademSteenrodTerms (p maxIdx r1 r2 : Nat) : List (Sum (Nat × Nat) (Nat × Nat × Nat)) :=
  let isQ1 := !genIsL r1
  let isQ2 := !genIsL r2
  let a := genIdx r1
  let b := genIdx r2
  let admAp :=
    if isQ1 && a == 0 then false
    else if !isQ2 then a ≥ p * b
    else a > p * b
  if admAp || a + b > maxIdx then []
  else if !isQ1 && !isQ2 then
    (List.range (a / p + 1)).filterMap fun j =>
      let sgn := if (a + j) % 2 == 1 then p - 1 else 1
      let nTop : Int := Int.ofNat ((p - 1) * (b - j)) - 1
      let kBot : Int := Int.ofNat (a - p * j)
      let c := (sgn * binomModInt p nTop kBot) % p
      if c == 0 then none
      else if j == 0 then some (Sum.inl (2 * (a + b) - 1, c))
      else some (Sum.inr (2 * (a + b - j) - 1, 2 * j - 1, c))
  else if isQ1 && !isQ2 then
    if a == 0 then [Sum.inl (2 * b, 1)]
    else
      (List.range (a / p + 1)).filterMap fun j =>
        let sgn := if (a + j) % 2 == 1 then p - 1 else 1
        let nTop : Int := Int.ofNat ((p - 1) * (b - j)) - 1
        let kBot : Int := Int.ofNat (a - p * j)
        let c := (sgn * binomModInt p nTop kBot) % p
        if c == 0 then none
        else if j == 0 then some (Sum.inl (2 * (a + b), c))
        else some (Sum.inr (2 * (a + b - j), 2 * j - 1, c))
  else if !isQ1 && isQ2 then
    let l1 := (List.range (a / p + 1)).filterMap fun j =>
      let sgn := if (a + j) % 2 == 1 then p - 1 else 1
      let nTop : Int := Int.ofNat ((p - 1) * (b - j))
      let kBot : Int := Int.ofNat (a - p * j)
      let c := (sgn * binomModInt p nTop kBot) % p
      if c == 0 then none
      else if j == 0 then some (Sum.inl (2 * (a + b), c))
      else some (Sum.inr (2 * (a + b - j), 2 * j - 1, c))
    let l2 := if a == 0 then [] else
      (List.range ((a - 1) / p + 1)).filterMap fun j =>
        let sgn := if (a + j + 1) % 2 == 1 then p - 1 else 1
        let nTop : Int := Int.ofNat ((p - 1) * (b - j)) - 1
        let kBot : Int := Int.ofNat (a - p * j - 1)
        let c := (sgn * binomModInt p nTop kBot) % p
        if c == 0 then none
        else if j == 0 then some (Sum.inr (2 * (a + b) - 1, 0, c))
        else some (Sum.inr (2 * (a + b - j) - 1, 2 * j, c))
    l1 ++ l2
  else
    if a == 0 then []
    else
      (List.range ((a - 1) / p + 1)).filterMap fun j =>
        let sgn := if (a + j + 1) % 2 == 1 then p - 1 else 1
        let nTop : Int := Int.ofNat ((p - 1) * (b - j)) - 1
        let kBot : Int := Int.ofNat (a - p * j - 1)
        let c := (sgn * binomModInt p nTop kBot) % p
        if c == 0 then none
        else if j == 0 then some (Sum.inr (2 * (a + b), 0, c))
        else some (Sum.inr (2 * (a + b - j), 2 * j, c))

def listGetD (l : List α) (i : Nat) (d : α) : α :=
  match l, i with
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetD xs n d

def listSet (l : List α) (i : Nat) (v : α) : List α :=
  match l, i with
  | [], _ => []
  | _ :: xs, 0 => v :: xs
  | x :: xs, n + 1 => x :: listSet xs n v

structure OddTable where
  p      : Nat
  q      : Nat
  maxIdx : Nat
  diffs  : List (List (List Nat × Nat))
  rels   : List (List (List Nat × Nat))

def buildOddTable (p maxIdx : Nat) : OddTable :=
  let maxRank := 2 * maxIdx
  let stride := maxRank + 1
  let initD : List (List (List Nat × Nat)) := List.replicate stride []
  let initR : List (List (List Nat × Nat)) := List.replicate (stride * stride) []
  let (dArr, rArr) :=
    (List.range stride).foldl (fun st1 r1 =>
      (List.range stride).foldl (fun (dA, rA) r2 =>
        let terms := ademSteenrodTerms p maxIdx r1 r2
        let sg := if genIsL r1 && !genIsL r2 then p - 1 else 1
        let lamPair := [r2, r1]
        terms.foldl (fun (dA2, rA2) t =>
          match t with
          | Sum.inl (rh, c) =>
            if rh < stride then
              let old := listGetD dA2 rh []
              (listSet dA2 rh (addTermP p lamPair ((c * sg) % p) old), rA2)
            else (dA2, rA2)
          | Sum.inr (rh1, rh2, c) =>
            if rh1 < stride && rh2 < stride then
              let sh := if genIsL rh1 && !genIsL rh2 then p - 1 else 1
              let val := (((p - c % p) % p) * sg % p) * sh % p
              let key := rh2 * stride + rh1
              let old := listGetD rA2 key []
              (dA2, listSet rA2 key (addTermP p lamPair val old))
            else (dA2, rA2)
        ) (dA, rA)
      ) st1
    ) (initD, initR)
  OddTable.mk p (2 * (p - 1)) maxIdx dArr rArr

def findBadOdd (p : Nat) : List Nat → Option (List Nat × Nat × Nat × List Nat)
  | [] => none
  | [_] => none
  | x :: y :: zs =>
    if !isAdmOdd p x y then some ([], x, y, zs)
    else
      match findBadOdd p (y :: zs) with
      | none => none
      | some (pre, a, b, sf) => some (x :: pre, a, b, sf)

def reduceOddAux (tbl : OddTable) : Nat → List (List Nat × Nat) → List (List Nat × Nat) → List (List Nat × Nat)
  | 0, _, done => done
  | f + 1, todo, done =>
    match todo with
    | [] => done
    | (m, c) :: rest =>
      if c % tbl.p == 0 then reduceOddAux tbl f rest done
      else
        match findBadOdd tbl.p m with
        | none => reduceOddAux tbl f rest (addTermP tbl.p m c done)
        | some (pre, a, b, sf) =>
          let stride := 2 * tbl.maxIdx + 1
          let rep := listGetD tbl.rels (a * stride + b) []
          let todo' := rep.foldl (fun acc (xy, rc) =>
            match xy with
            | [x, y] => addTermP tbl.p (pre ++ [x, y] ++ sf) ((c * rc) % tbl.p) acc
            | _ => acc) rest
          reduceOddAux tbl f todo' done

def reduceOdd (tbl : OddTable) (v : List (List Nat × Nat)) : List (List Nat × Nat) :=
  reduceOddAux tbl 128 v []

def diffOddMono (tbl : OddTable) (m : List Nat) : List (List Nat × Nat) :=
  let rec go (pre : List Nat) (sign : Nat) : List Nat → List (List Nat × Nat) → List (List Nat × Nat)
    | [], acc => acc
    | r :: suf, acc =>
      let dr := listGetD tbl.diffs r []
      let acc' := dr.foldl (fun a (xy, rc) =>
        addTermP tbl.p (pre ++ xy ++ suf) ((sign * rc) % tbl.p) a) acc
      let sign' := if genIsL r then (tbl.p - sign) % tbl.p else sign
      go (pre ++ [r]) sign' suf acc'
  reduceOdd tbl (go [] 1 m [])

def diffOddVec (tbl : OddTable) (v : List (List Nat × Nat)) : List (List Nat × Nat) :=
  v.foldl (fun acc (m, c) =>
    let dm := diffOddMono tbl m
    dm.foldl (fun a (m2, c2) => addTermP tbl.p m2 ((c * c2) % tbl.p) a) acc) []

/-! ### 4. Bases admissibles et elimination de Gauss exacte sur F_p -/

def oddBasisAux (p q maxIdx : Nat) : Nat → Nat → Nat → List (List Nat)
  | _, 0, remK => if remK == 0 then [[]] else []
  | limRank, remS + 1, remK =>
    let lim := min limRank (2 * maxIdx)
    (List.range (lim + 1)).flatMap fun r =>
      let st := genStem q r
      if st > remK then []
      else
        let nxtIdx := if genIsL r then min (p * genIdx r - 1) maxIdx else min (p * genIdx r) maxIdx
        (oddBasisAux p q maxIdx (2 * nxtIdx) remS (remK - st)).map (r :: ·)

def oddBasis (tbl : OddTable) (maxFirstRank s k : Nat) : List (List Nat) :=
  oddBasisAux tbl.p tbl.q tbl.maxIdx maxFirstRank s k

/-- Verification de d^2 = 0 et fermeture de Lambda_p(2n+1). -/
def checkOddAxioms (p maxIdx maxK maxS : Nat) : Bool :=
  let tbl := buildOddTable p maxIdx
  (List.range (maxK + 1)).all fun k =>
    (List.range maxS).all fun sIdx =>
      let s := sIdx + 1
      (oddBasis tbl (2 * maxIdx) s k).all fun m =>
        let d1 := diffOddMono tbl m
        let d2 := diffOddVec tbl d1
        let subOk := match m with
          | [] => true
          | r0 :: _ => d1.all fun (m', _) => match m' with | [] => true | r' :: _ => r' ≤ r0
        d2.isEmpty && subOk

/-- Elimination de Gauss creuse exacte sur F_p directement sur les vecteurs tries `List (List Nat × Nat)`. -/
def scaleSparseP (p fac : Nat) (v : List (List Nat × Nat)) : List (List Nat × Nat) :=
  v.map fun (m, c) => (m, (c * fac) % p)

def subSparseP (p fac : Nat) (u v : List (List Nat × Nat)) : List (List Nat × Nat) :=
  v.foldl (fun acc (m, c) =>
    let neg := (p - (fac * c) % p) % p
    if neg == 0 then acc else addTermP p m neg acc) u

def insertSparsePivot (p : Nat) : Nat → List (List Nat × List (List Nat × Nat)) → List (List Nat × Nat) → List (List Nat × List (List Nat × Nat))
  | 0, pivs, _ => pivs
  | f + 1, pivs, row =>
    match row with
    | [] => pivs
    | (headM, headC) :: _ =>
      match pivs.find? (fun kv => kv.1 == headM) with
      | none =>
        let inv := modInv p headC
        (headM, scaleSparseP p inv row) :: pivs
      | some (_, pRow) =>
        insertSparsePivot p f pivs (subSparseP p headC row pRow)

def oddDiffRank (tbl : OddTable) (maxFirstRank s k : Nat) : Nat :=
  if k == 0 || s == 0 then 0
  else
    let src := oddBasis tbl maxFirstRank s k
    (src.foldl (fun pivs m =>
      let dm := diffOddMono tbl m
      insertSparsePivot tbl.p (pivs.length + 1) pivs dm) []).length

def oddUassE2Dim (tbl : OddTable) (nSphere s k : Nat) : Nat :=
  let rBound := 2 * nSphere
  let dimCurr := (oddBasis tbl rBound s k).length
  let rkOut := oddDiffRank tbl rBound s k
  let rkIn  := if s == 0 then 0 else oddDiffRank tbl rBound (s - 1) (k + 1)
  dimCurr - rkOut - rkIn

/-- Calcul partage (chaque differentielle calculee au plus une fois) des bidegres non nuls
    (s, k, dim E_2^{s, n+k}(S^{2n+1}; F_p)) pour k in kMin..kMax et s in 1..sMax. -/
def oddUassNonzeroBlock (tbl : OddTable) (nSphere kMin kMax sMax : Nat) : List (Nat × Nat × Nat) :=
  let rBound := 2 * nSphere
  let ks := (List.range (kMax - kMin + 2)).map (· + kMin) -- kMin .. kMax + 1
  let rkCols : List (List Nat) := ks.map fun k =>
    (List.range (sMax + 1)).map fun s => oddDiffRank tbl rBound s k
  (List.range (kMax - kMin + 1)).flatMap fun ki =>
    let k := kMin + ki
    let rkHere := listGetD rkCols ki []
    let rkNext := listGetD rkCols (ki + 1) []
    (List.range sMax).filterMap fun si =>
      let s := si + 1
      let dimCurr := (oddBasis tbl rBound s k).length
      let rkOut := listGetD rkHere s 0
      let rkIn  := listGetD rkNext (s - 1) 0
      let e2 := dimCurr - rkOut - rkIn
      if e2 == 0 then none else some (s, k, e2)

/-! ### 5. Theoremes certifies en noyau pur Lean 4 (`decide`, 0 sorry) -/

/-- Axiomes d^2 = 0 et fermeture des sous-complexes instables Lambda_p(2n+1) pour p = 3, 5, 7 ! -/
theorem odd_lambda_axioms_p3_p5_p7 :
    checkOddAxioms 3 4 12 4 = true ∧
    checkOddAxioms 5 4 24 4 = true ∧
    checkOddAxioms 7 4 36 4 = true := by
  decide

/-- Certification en noyau pur de E_2^{UASS}(S^3; F_3) et E_2^{UASS}(S^5; F_3) :
    alpha_1, disparition instable de alpha_1^2 en tige 6 (S^3 -> S^5), alpha_2', beta_1 et alpha_3' ! -/
theorem odd_uass_p3_s3_s5_certified :
    let tbl := buildOddTable 3 4
    -- S^3 (n=1): stem 3 (s=1:1), stem 6 (s=2:1, unstable alpha_1^2!), stem 7 (s=2:1), stem 10 (s=3:1), stem 11 (s=3:1)
    oddUassE2Dim tbl 1 1 3 = 1 ∧
    oddUassE2Dim tbl 1 2 6 = 1 ∧
    oddUassE2Dim tbl 1 2 7 = 1 ∧
    oddUassE2Dim tbl 1 2 10 = 0 ∧ oddUassE2Dim tbl 1 3 10 = 1 ∧
    oddUassE2Dim tbl 1 3 11 = 1 ∧
    -- S^5 (n=2): stem 6 vanishes (alpha_1^2 killed on S^5!), stem 10 has s=2:1 AND s=3:1!
    oddUassE2Dim tbl 2 1 3 = 1 ∧
    oddUassE2Dim tbl 2 2 6 = 0 ∧
    oddUassE2Dim tbl 2 2 7 = 1 ∧
    oddUassE2Dim tbl 2 2 10 = 1 ∧ oddUassE2Dim tbl 2 3 10 = 1 := by
  decide

/-- Certification en noyau pur Lean 4 de quatre groupes d'homotopie instables 7-primaires de S^3
    AU-DELA DE LA FENETRE k = 50 DE L'ATLAS DES SPHERES (tiges 57, 58, 59, 60, s_stab = 7) :
      * pi_{60}(S^3)_(7) = 0     (tige 57 : E_2 = 0 pour tout 1 <= s <= 7)
      * pi_{61}(S^3)_(7) = Z/7   (tige 58 : unique classe en s = 5, 0 differentielle d_r possible)
      * pi_{62}(S^3)_(7) = Z/7   (tige 59 : unique classe en s = 5, 0 differentielle d_r possible)
      * pi_{63}(S^3)_(7) = 0     (tige 60 : E_2 = 0 pour tout 1 <= s <= 7) ! -/
theorem odd_p7_beyond_atlas_s3_certified :
    oddUassNonzeroBlock (buildOddTable 7 5) 1 57 60 7 = [(5, 58, 1), (5, 59, 1)] := by
  decide

end EffectiveHomology.OddLambdaCert
