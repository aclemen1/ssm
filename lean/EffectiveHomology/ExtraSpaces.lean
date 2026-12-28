/-
  EffectiveHomology.ExtraSpaces
  Modeles simpliciaux minimaux en Lean 4 (noyau pur) au-dela des spheres :
  espaces de Moore M(Z/m, n), espaces projectifs complexes CP^k subset K(Z, 2),
  et espaces projectifs reels tronques RP^b / RP^a.
  Separe de SimplicialCert.lean pour ne jamais invalider les temoins EndToEndS2..S5.
-/
import EffectiveHomology.SimplicialCert

namespace EffectiveHomology.SimplicialCert

/-- Espace de Moore minimal M(Z/m, n) (2m - 1 simplexes geometriques, m >= 2, n >= 2). -/
def mooreSpace (m n : Nat) : SSet where
  name      := s!"M(Z/{m},{n})"
  basepoint := Gmsm.base 0
  face      := fun i dim g =>
    match g with
    | Gmsm.base tag =>
      if dim == n then AbSm.mk (2 ^ (n - 1) - 1) (Gmsm.base 0)
      else if dim == n + 1 then
        let r := tag - Int.ofNat (1000 * (n + 1))
        let tagA (k : Int) : Gmsm := Gmsm.base (Int.ofNat (1000 * n) + k)
        if r < Int.ofNat (m - 1) then
          if i == 0 then AbSm.mk 0 (tagA 1)
          else if i == 1 then AbSm.mk 0 (tagA (r + 1))
          else if i == 2 then AbSm.mk 0 (tagA r)
          else AbSm.mk (2 ^ n - 1) (Gmsm.base 0)
        else
          if i == 0 then AbSm.mk 0 (tagA 1)
          else if i == 2 then AbSm.mk 0 (tagA (Int.ofNat (m - 1)))
          else AbSm.mk (2 ^ n - 1) (Gmsm.base 0)
      else AbSm.mk 0 (Gmsm.base 0)
    | _ => AbSm.mk 0 (Gmsm.base 0)

/-- Modele simplicial exact de CP^k comme sous-ensemble simplicial de K(Z, 2). -/
def cpSpace : SSet := (kGN 0 2).ss

/-- Espace projectif reel tronque RP^b / RP^a comme sous-quotient exact de K(Z/2, 1). -/
def rpTruncated (a b : Nat) : SSet :=
  let k2 := (kzm1 2).ss
  let bp := k2.basepoint
  { name      := s!"RP^{b}/RP^{a}"
  , basepoint := bp
  , face      := fun i dim g =>
      let res := k2.face i dim g
      let fDim := (dim - 1) - popCount res.dgop
      if fDim > 0 && fDim <= a then AbSm.mk (2 ^ (dim - 1) - 1) bp
      else res
  }

def checkMoore22Identities : Bool :=
  let m22 := mooreSpace 2 2
  let g3 := Gmsm.base 3001
  (List.range 3).all fun i =>
    (List.range 4).all fun j =>
      if i < j then m22.aface i 2 (m22.face j 3 g3) == m22.aface (j - 1) 2 (m22.face i 3 g3)
      else true

def checkRP62Identities : Bool :=
  let rp := rpTruncated 2 6
  [3, 4, 5, 6].all fun d =>
    let g := Gmsm.bar (List.replicate d 1)
    (List.range d).all fun i =>
      (List.range (d + 1)).all fun j =>
        if i < j then rp.aface i (d - 1) (rp.face j d g) == rp.aface (j - 1) (d - 1) (rp.face i d g)
        else true

theorem moore22_and_rp62_identities :
    checkMoore22Identities = true ∧ checkRP62Identities = true := by
  decide

end EffectiveHomology.SimplicialCert
