/-
  EffectiveHomology.SimplicialCert
  Ensembles simpliciaux, spheres minimales S^n, espaces d'Eilenberg-MacLane
  K(Z, n) / K(Z/m, n) via W-bar, produits cartesiens tordus B x_tau F,
  operateur tordant universel, et verificateur bout-en-bout en noyau pur Lean 4
  des chaines simpliciales g : C_hat_*(X_m) -> C_*(X_m) (0 sorry, 0 axiom, decide).
-/
import EffectiveHomology.ChainAlgebra

namespace EffectiveHomology.SimplicialCert

open EffectiveHomology.CertSNF

/-! ### 1. Arithmetique bitmask des operateurs de degenerescence (Dgop) -/

def popCountAux (fuel m acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    if m == 0 then acc
    else popCountAux f (m / 2) (acc + m % 2)

def popCount (m : Nat) : Nat := popCountAux 64 m 0

def testBit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1

def dgopIndicesAux (fuel i m : Nat) : List Nat :=
  match fuel with
  | 0 => []
  | f + 1 =>
    if m == 0 then []
    else
      let rest := dgopIndicesAux f (i + 1) (m / 2)
      if m % 2 == 1 then i :: rest else rest

def dgopIndices (m : Nat) : List Nat := dgopIndicesAux 64 0 m

def dgopInsert (dgop i : Nat) : Nat :=
  let p := 2 ^ i
  let low := dgop % p
  let high := dgop / p
  (high * 2 * p) + p + low

def dgopCompose (d1 d2 : Nat) : Nat :=
  (dgopIndices d1).foldl dgopInsert d2

/-- Commutation d_i o s_{dgop} = s_{newDgop} o d_{newI} (none si annihilation). -/
def dgopFace (i dgop : Nat) : Nat × Option Nat :=
  if dgop == 0 then (0, some i)
  else
    let rec go (bits : List Nat) (curI acc : Nat) : Nat × Option Nat :=
      match bits with
      | [] => (acc, some curI)
      | b :: bs =>
        if curI < b then
          go bs curI (acc + 2 ^ (b - 1))
        else if curI == b || curI == b + 1 then
          let rest := bs.foldl (fun a r => a + 2 ^ r) acc
          (rest, none)
        else
          go bs (curI - 1) (acc + 2 ^ b)
    go (dgopIndices dgop).reverse i 0

def extractCommonDgopAux (fuel b sh r1 r2 common d1 d2 : Nat) : Nat × Nat × Nat :=
  match fuel with
  | 0 => (common, r1, r2)
  | f + 1 =>
    if d1 / (2 ^ b) == 0 && d2 / (2 ^ b) == 0 then (common, r1, r2)
    else if testBit common b then
      extractCommonDgopAux f (b + 1) (sh + 1) r1 r2 common d1 d2
    else
      let r1' := if testBit d1 b then r1 + 2 ^ (b - sh) else r1
      let r2' := if testBit d2 b then r2 + 2 ^ (b - sh) else r2
      extractCommonDgopAux f (b + 1) sh r1' r2' common d1 d2

def bitAndAux (fuel i a b acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    if a == 0 || b == 0 then acc
    else
      let bit := if a % 2 == 1 && b % 2 == 1 then 2 ^ i else 0
      bitAndAux f (i + 1) (a / 2) (b / 2) (acc + bit)

def bitAnd (a b : Nat) : Nat := bitAndAux 64 0 a b 0

def extractCommonDgop (d1 d2 : Nat) : Nat × Nat × Nat :=
  let common := bitAnd d1 d2
  if common == 0 then (0, d1, d2)
  else extractCommonDgopAux 64 0 0 0 0 common d1 d2

/-! ### 2. Simplexes geometriques (Gmsm) et abstraits (AbSm) -/

mutual
  inductive Gmsm where
    | base : Int → Gmsm
    | bar  : List Int → Gmsm
    | wbar : List AbSm → Gmsm
    | crpr : AbSm → AbSm → Gmsm
    deriving Repr

  inductive AbSm where
    | mk : Nat → Gmsm → AbSm
    deriving Repr
end

mutual
  def gmsmEq : Gmsm → Gmsm → Bool
    | Gmsm.base a, Gmsm.base b => a == b
    | Gmsm.bar xs, Gmsm.bar ys => xs == ys
    | Gmsm.wbar xs, Gmsm.wbar ys => absmListEq xs ys
    | Gmsm.crpr a1 b1, Gmsm.crpr a2 b2 => absmEq a1 a2 && absmEq b1 b2
    | _, _ => false

  def absmEq : AbSm → AbSm → Bool
    | AbSm.mk d1 g1, AbSm.mk d2 g2 => d1 == d2 && gmsmEq g1 g2

  def absmListEq : List AbSm → List AbSm → Bool
    | [], [] => true
    | x :: xs, y :: ys => absmEq x y && absmListEq xs ys
    | _, _ => false
end

instance : BEq Gmsm := ⟨gmsmEq⟩
instance : BEq AbSm := ⟨absmEq⟩

def AbSm.dgop : AbSm → Nat
  | AbSm.mk d _ => d

def AbSm.gmsm : AbSm → Gmsm
  | AbSm.mk _ g => g

def makeCrPr (a1 a2 : AbSm) : AbSm :=
  let (common, r1, r2) := extractCommonDgop a1.dgop a2.dgop
  AbSm.mk common (Gmsm.crpr (AbSm.mk r1 a1.gmsm) (AbSm.mk r2 a2.gmsm))

/-! ### 3. Ensembles simpliciaux (SSet) et spheres minimales S^n -/

structure SSet where
  name      : String
  face      : Nat → Nat → Gmsm → AbSm
  basepoint : Gmsm

def SSet.aface (ss : SSet) (i dim : Nat) (ab : AbSm) : AbSm :=
  match ab with
  | AbSm.mk 0 g => ss.face i dim g
  | AbSm.mk dgop g =>
    match dgopFace i dgop with
    | (newDgop, none) => AbSm.mk newDgop g
    | (newDgop, some newI) =>
      let gmsmDim := dim - popCount dgop
      let inner := ss.face newI gmsmDim g
      AbSm.mk (dgopCompose newDgop inner.dgop) inner.gmsm

def adegen (i : Nat) (ab : AbSm) : AbSm :=
  AbSm.mk (dgopInsert ab.dgop i) ab.gmsm

/-- Sphere simpliciale minimale S^n = Delta[n] / dDelta[n] (2 simplexes geometriques). -/
def sphere (n : Nat) : SSet where
  name      := s!"S^{n}"
  face      := fun _ _ _ => AbSm.mk (2 ^ (n - 1) - 1) (Gmsm.base 0)
  basepoint := Gmsm.base 0

/-- Verification des identites simpliciales de S^n pour tout 0 <= i < j <= n. -/
def checkSphereIdentities (n : Nat) : Bool :=
  (List.range n).all fun i =>
    (List.range (n + 1)).all fun j =>
      if i < j then
        (sphere n).aface i (n - 1) ((sphere n).face j n (Gmsm.base n)) ==
        (sphere n).aface (j - 1) (n - 1) ((sphere n).face i n (Gmsm.base n))
      else true

theorem sphere_identities_2_to_8 :
    checkSphereIdentities 2 = true ∧
    checkSphereIdentities 3 = true ∧
    checkSphereIdentities 4 = true ∧
    checkSphereIdentities 5 = true ∧
    checkSphereIdentities 6 = true ∧
    checkSphereIdentities 7 = true ∧
    checkSphereIdentities 8 = true := by
  decide

/-! ### 4. Groupes abeliens simpliciaux K(Z, n), K(Z/m, n) et W-bar(A) -/

structure AbSGrp where
  ss   : SSet
  zero : Nat → AbSm
  add  : Nat → AbSm → AbSm → AbSm
  neg  : Nat → AbSm → AbSm

def normalizeBarTuple (vals : List Int) : AbSm :=
  let rec go (idx dgop : Nat) (acc : List Int) (xs : List Int) : AbSm :=
    match xs with
    | [] => AbSm.mk dgop (Gmsm.bar acc.reverse)
    | v :: rest =>
      if v == 0 then go (idx + 1) (dgop + 2 ^ idx) acc rest
      else go (idx + 1) dgop (v :: acc) rest
  go 0 0 [] vals

def expandBarAux (m : Nat) : Nat → Nat → List Int → List Int
  | 0, _, _ => []
  | remDim + 1, i, rem =>
    if testBit m i then 0 :: expandBarAux m remDim (i + 1) rem
    else match rem with
         | y :: ys => y :: expandBarAux m remDim (i + 1) ys
         | [] => 0 :: expandBarAux m remDim (i + 1) []

def expandBarAbSm (dim : Nat) (ab : AbSm) : List Int :=
  match ab with
  | AbSm.mk 0 (Gmsm.bar xs) => xs
  | AbSm.mk m (Gmsm.bar xs) => expandBarAux m dim 0 xs
  | _ => []

def intMod (a : Int) (m : Nat) : Int :=
  let mI : Int := m
  ((a % mI) + mI) % mI

def listReplacePair (xs : List Int) (idx : Nat) (f : Int → Int → Int) : List Int :=
  match idx, xs with
  | 0, a :: b :: tl => f a b :: tl
  | k + 1, a :: tl  => a :: listReplacePair tl k f
  | _, ys           => ys

def kz1 : AbSGrp where
  ss := {
    name := "K(Z,1)"
    basepoint := Gmsm.bar []
    face := fun i dim g =>
      match g with
      | Gmsm.bar xs =>
        if i == 0 then normalizeBarTuple xs.tail
        else if i == dim then normalizeBarTuple xs.dropLast
        else normalizeBarTuple (listReplacePair xs (i - 1) (· + ·))
      | _ => AbSm.mk 0 (Gmsm.bar [])
  }
  zero := fun dim => AbSm.mk (2 ^ dim - 1) (Gmsm.bar [])
  add  := fun dim a b =>
    normalizeBarTuple (List.zipWith (· + ·) (expandBarAbSm dim a) (expandBarAbSm dim b))
  neg  := fun _ ab =>
    match ab with
    | AbSm.mk d (Gmsm.bar xs) => AbSm.mk d (Gmsm.bar (xs.map (- ·)))
    | x => x

def kzm1 (m : Nat) : AbSGrp where
  ss := {
    name := s!"K(Z/{m},1)"
    basepoint := Gmsm.bar []
    face := fun i dim g =>
      match g with
      | Gmsm.bar xs =>
        if i == 0 then normalizeBarTuple xs.tail
        else if i == dim then normalizeBarTuple xs.dropLast
        else normalizeBarTuple (listReplacePair xs (i - 1) (fun a b => intMod (a + b) m))
      | _ => AbSm.mk 0 (Gmsm.bar [])
  }
  zero := fun dim => AbSm.mk (2 ^ dim - 1) (Gmsm.bar [])
  add  := fun dim a b =>
    normalizeBarTuple (List.zipWith (fun x y => intMod (x + y) m) (expandBarAbSm dim a) (expandBarAbSm dim b))
  neg  := fun _ ab =>
    match ab with
    | AbSm.mk d (Gmsm.bar xs) => AbSm.mk d (Gmsm.bar (xs.map (fun x => intMod (-x) m)))
    | x => x

def wbarIsDegenAt (A : AbSGrp) (dim : Nat) (w : List AbSm) (i : Nat) : Bool :=
  let wi := w.getD i (A.zero (dim - 1 - i))
  (wi == A.zero (dim - 1 - i)) &&
  (List.range i).all fun t =>
    let wt := w.getD t (A.zero 0)
    testBit wt.dgop (i - 1 - t)

def wbarStripS (w : List AbSm) (i : Nat) : List AbSm :=
  let front := (List.range i).map fun t =>
    let wt := w.getD t (AbSm.mk 0 (Gmsm.base 0))
    let (nd, _) := dgopFace (i - 1 - t) wt.dgop
    AbSm.mk nd wt.gmsm
  front ++ w.drop (i + 1)

def wbarNormalizeAux (A : AbSGrp) (fuel curDim : Nat) (cur : List AbSm) (i : Int) (extracted : List Nat) : AbSm :=
  match fuel with
  | 0 => AbSm.mk (extracted.foldl dgopInsert 0) (Gmsm.wbar cur)
  | f + 1 =>
    if i < 0 then
      AbSm.mk (extracted.foldl dgopInsert 0) (Gmsm.wbar cur)
    else
      let iu := i.toNat
      if wbarIsDegenAt A curDim cur iu then
        let cur' := wbarStripS cur iu
        let dim' := curDim - 1
        let nextI : Int := if dim' == 0 then -1 else min i (Int.ofNat (dim' - 1))
        wbarNormalizeAux A f dim' cur' nextI (iu :: extracted)
      else
        wbarNormalizeAux A f curDim cur (i - 1) extracted

def wbarNormalize (A : AbSGrp) (dim : Nat) (w : List AbSm) : AbSm :=
  let startI : Int := if dim == 0 then -1 else Int.ofNat (dim - 1)
  wbarNormalizeAux A (dim * 2 + 2) dim w startI []

def wbarExpand (A : AbSGrp) (dim : Nat) (ab : AbSm) : List AbSm :=
  match ab with
  | AbSm.mk dgop (Gmsm.wbar g0) =>
    let curDim0 := dim - popCount dgop
    let step (st : List AbSm × Nat) (i : Nat) : List AbSm × Nat :=
      let (cur, curDim) := st
      let pre := cur.take i
      let suf := cur.drop i
      let front := (List.range pre.length).map fun t =>
        adegen (i - 1 - t) (pre.getD t (AbSm.mk 0 (Gmsm.base 0)))
      let mid := A.zero (curDim - i)
      (front ++ mid :: suf, curDim + 1)
    ((dgopIndices dgop).foldl step (g0, curDim0)).1
  | _ => []

def wbar (A : AbSGrp) (label : String) : AbSGrp where
  ss := {
    name := label
    basepoint := Gmsm.wbar []
    face := fun i dim g =>
      match g with
      | Gmsm.wbar w =>
        if i == 0 then wbarNormalize A (dim - 1) w.tail
        else if i == dim then
          let nw := (List.range (dim - 1)).map fun t =>
            A.ss.aface (dim - 1 - t) (dim - 1 - t) (w.getD t (A.zero 0))
          wbarNormalize A (dim - 1) nw
        else
          let front := (List.range (i - 1)).map fun t =>
            A.ss.aface (i - 1 - t) (dim - 1 - t) (w.getD t (A.zero 0))
          let d0Prev := A.ss.aface 0 (dim - i) (w.getD (i - 1) (A.zero 0))
          let mid := A.add (dim - 1 - i) d0Prev (w.getD i (A.zero 0))
          let back := w.drop (i + 1)
          wbarNormalize A (dim - 1) (front ++ mid :: back)
      | _ => AbSm.mk 0 (Gmsm.wbar [])
  }
  zero := fun dim => AbSm.mk (2 ^ dim - 1) (Gmsm.wbar [])
  add  := fun dim x y =>
    let wx := wbarExpand A dim x
    let wy := wbarExpand A dim y
    let ws := (List.range dim).map fun t =>
      A.add (dim - 1 - t) (wx.getD t (A.zero 0)) (wy.getD t (A.zero 0))
    wbarNormalize A dim ws
  neg  := fun dim x =>
    let wx := wbarExpand A dim x
    let wn := (List.range dim).map fun t =>
      A.neg (dim - 1 - t) (wx.getD t (A.zero 0))
    wbarNormalize A dim wn

def kGN (modulus : Nat) : Nat → AbSGrp
  | 0 => if modulus == 0 then kz1 else kzm1 modulus
  | 1 => if modulus == 0 then kz1 else kzm1 modulus
  | n + 1 =>
    let prev := kGN modulus n
    let lbl := if modulus == 0 then s!"K(Z,{n+1})" else s!"K(Z/{modulus},{n+1})"
    wbar prev lbl

/-! ### 5. Operateur tordant universel et produit cartesien tordu B x_tau F -/

def extractFaceByVertices (ss : SSet) (dim : Nat) (ab : AbSm) (verts : List Nat) : AbSm :=
  let js := (List.range (dim + 1)).reverse
  (js.foldl (fun (st : Nat × AbSm) j =>
    let (cDim, cur) := st
    if verts.contains j then (cDim, cur)
    else (cDim - 1, ss.aface j cDim cur)
  ) (dim, ab)).2

def classifyCocycleOnDelta (r q modulus : Nat) (cocOnVerts : List Nat → Int) : AbSm :=
  let kR := kGN modulus r
  if q < r then kR.zero q
  else
    match r with
    | 0 => kR.zero q
    | 1 =>
      let vals := (List.range q).map fun t =>
        let v := cocOnVerts [t, t + 1]
        if modulus > 0 then intMod v modulus else v
      normalizeBarTuple vals
    | r' + 1 =>
      let kPrev := kGN modulus r'
      let coords := (List.range q).map fun s =>
        let d := q - s
        if d - 1 < r' then kPrev.zero (d - 1)
        else
          let deriv (verts : List Nat) : Int :=
            let shifted := verts.map (· + (s + 1))
            let v1 := cocOnVerts (s :: shifted)
            let v2 := if verts.head? == some 0 then 0 else cocOnVerts ((s + 1) :: shifted)
            let df := v1 - v2
            if modulus > 0 then intMod df modulus else df
          classifyCocycleOnDelta r' (d - 1) modulus deriv
      wbarNormalize kPrev q coords

def cocycleToTwist (B : SSet) (m modulus : Nat) (cocOnGmsm : Gmsm → Int) : Nat → AbSm → AbSm :=
  let r := m - 1
  let kR := kGN modulus r
  let evalTau (ab : AbSm) : Int :=
    if ab.dgop != 0 then 0
    else
      let v := cocOnGmsm ab.gmsm
      if modulus > 0 then intMod v modulus else v
  fun q abB =>
    if q < m || testBit abB.dgop 0 then kR.zero (q - 1)
    else
      let derivB (verts : List Nat) : Int :=
        let shifted := verts.map (· + 1)
        let v1 := evalTau (extractFaceByVertices B q abB (0 :: shifted))
        let v2 := if verts.head? == some 0 then 0 else evalTau (extractFaceByVertices B q abB (1 :: shifted))
        let df := v1 - v2
        if modulus > 0 then intMod df modulus else df
      classifyCocycleOnDelta r (q - 1) modulus derivB

def twistedProduct (B : SSet) (F : AbSGrp) (twist : Nat → AbSm → AbSm) (label : String) : SSet where
  name := label
  basepoint := Gmsm.crpr (AbSm.mk 0 B.basepoint) (AbSm.mk 0 F.ss.basepoint)
  face := fun i dim g =>
    match g with
    | Gmsm.crpr ab af =>
      if i == 0 then
        let fb := B.aface 0 dim ab
        let ff := F.add (dim - 1) (twist dim ab) (F.ss.aface 0 dim af)
        makeCrPr fb ff
      else
        makeCrPr (B.aface i dim ab) (F.ss.aface i dim af)
    | _ => AbSm.mk 0 (Gmsm.base 0)

/-! ### 6. Combinaisons lineaires simpliciales et verificateur bout-en-bout -/

abbrev SComb := List (Gmsm × Int)

def scombAddTerm (acc : SComb) (g : Gmsm) (c : Int) : SComb :=
  if c == 0 then acc
  else
    match acc with
    | [] => [(g, c)]
    | (g', c') :: rest =>
      if g == g' then
        let nc := c + c'
        if nc == 0 then rest else (g', nc) :: rest
      else (g', c') :: scombAddTerm rest g c

def scombAddScaled (acc : SComb) (s : Int) (src : SComb) : SComb :=
  if s == 0 then acc
  else src.foldl (fun a (g, c) => scombAddTerm a g (s * c)) acc

def scombNormalize (c : SComb) : SComb :=
  c.foldl (fun a (g, v) => scombAddTerm a g v) []

def scombEq (a b : SComb) : Bool :=
  (scombAddScaled (scombNormalize a) (-1) (scombNormalize b)).isEmpty

/-- Differentielle simpliciale normalisee d_q : C_q(X) -> C_{q-1}(X) sur un Gmsm. -/
def simplicialDiffGen (X : SSet) (deg : Nat) (g : Gmsm) : SComb :=
  if deg == 0 then []
  else
    (List.range (deg + 1)).foldl (fun acc i =>
      let f := X.face i deg g
      if f.dgop == 0 then
        let sgn : Int := if i % 2 == 1 then -1 else 1
        scombAddTerm acc f.gmsm sgn
      else acc
    ) []

def simplicialDiff (X : SSet) (deg : Nat) (c : SComb) : SComb :=
  c.foldl (fun acc (g, coeff) => scombAddScaled acc coeff (simplicialDiffGen X deg g)) []

/--
  Table d'evaluation explicite d'un cocycle simplicial tau : X_m -> G
  (par association finie sur les m-simplexes geometriques visites ; 0 ailleurs).
-/
def lookupCocycle (tbl : List (Gmsm × Int)) (g : Gmsm) : Int :=
  match tbl.find? (fun (k, _) => k == g) with
  | some (_, v) => v
  | none => 0

/--
  Temoin simplicial bout-en-bout pour un etage m de la tour de Whitehead :
  verifie DIRECTEMENT sur le vrai espace simplicial X (construit depuis `sphere n`
  en Lean 4 pur par `twistedProduct` + `cocycleToTwist`) que :
  1. Les images `gPrev`, `gCurr`, `gNext` forment un VRAI morphisme de chaines
     g : C_hat_*(X) -> C_*(X) :
       d^{C_*(X)}_m(gCurr[j])   = sum_i mOut[i,j] * gPrev[i]
       d^{C_*(X)}_{m+1}(gNext[j]) = sum_i mIn[i,j] * gCurr[i]
  2. La projection `fCurr` (definie sur les simplexes de `gCurr`) est une RETRACTION EXACTE :
       fCurr(gCurr[j]) = e_j (donc gCurr est injectif et C_hat_m est facteur direct de C_m(X) !).
  3. Le certificat SNF `stageCert` de (mOut, mIn) est valide (`stageCert.isValid = true`).
-/
structure SimplicialStageWitness where
  stageCert : HomologyStageCert
  gPrev     : List SComb                    -- taille = dimPrev
  gCurr     : List SComb                    -- taille = dimCurr
  gNext     : List SComb                    -- taille = dimNext
  fCurrTbl  : List (Gmsm × List Int)        -- f_m(s) en coordonnees dans C_hat_m (taille dimCurr)
  deriving Repr

def evalFOnComb (tbl : List (Gmsm × List Int)) (dim : Nat) (c : SComb) : List Int :=
  c.foldl (fun acc (g, coeff) =>
    match tbl.find? (fun (k, _) => k == g) with
    | none => acc
    | some (_, vec) => List.zipWith (fun a b => a + coeff * b) acc vec
  ) (List.replicate dim 0)

def linearCombOfChains (col : List Int) (basisChains : List SComb) : SComb :=
  (List.zip col basisChains).foldl (fun acc (c, ch) => scombAddScaled acc c ch) []

def SimplicialStageWitness.isValid (X : SSet) (w : SimplicialStageWitness) : Bool :=
  let s := w.stageCert
  let m := s.degree
  -- 1. Certificat SNF valide (donc H_m(C_hat) ≅ expectedGroup par stageCert_homology_sound)
  s.isValid &&
  -- 2. Bonnes longueurs des listes de chaines simpliciales
  w.gPrev.length == s.dimPrev &&
  w.gCurr.length == s.dimCurr &&
  w.gNext.length == s.dimNext &&
  -- 3. Morphisme de chaines en degre m : d_m^{C_*(X)}(gCurr[j]) = sum_i mOut[i,j] gPrev[i]
  (List.range s.dimCurr).all (fun j =>
    let lhs := simplicialDiff X m (w.gCurr.getD j [])
    let colJ := (List.range s.dimPrev).map (fun i => matAt s.mOut i j)
    let rhs := linearCombOfChains colJ w.gPrev
    scombEq lhs rhs
  ) &&
  -- 4. Morphisme de chaines en degre m+1 : d_{m+1}^{C_*(X)}(gNext[j]) = sum_i mIn[i,j] gCurr[i]
  (List.range s.dimNext).all (fun j =>
    let lhs := simplicialDiff X (m + 1) (w.gNext.getD j [])
    let colJ := (List.range s.dimCurr).map (fun i => matAt s.mIn i j)
    let rhs := linearCombOfChains colJ w.gCurr
    scombEq lhs rhs
  ) &&
  -- 5. Section / retraction exacte : fCurr(gCurr[j]) = e_j pour tout j
  (List.range s.dimCurr).all (fun j =>
    let img := evalFOnComb w.fCurrTbl s.dimCurr (w.gCurr.getD j [])
    let ej  := (List.range s.dimCurr).map (fun i => if i == j then (1 : Int) else 0)
    img == ej
  )

end EffectiveHomology.SimplicialCert
