/-
  EffectiveHomology.Certificates.CertBarEM
  Certificats noyau pur Lean 4 (decide) de l'extension de Kan derivee
  (Bar bilatere / Eilenberg-Moore) : d_1 sur Z[t]/(t^3) et d_2 de Massey
  par zig-zag authentique a 3 termes [a|b|c] + [x|c] + [a|y].
  0 sorry, 0 axiom, 0 native_decide.
-/
import EffectiveHomology.FilteredSpectral

namespace EffectiveHomology.Certificates.CertBarEM
open EffectiveHomology.FilteredSpectral

/- Certificat auto-genere par SSM.Spectral (Bar(Z, Z[t]/(t^3), Z)) -/
def bar_cp2_trunc_complex : FiniteFilteredComplex :=
  { gens := [⟨0, 0⟩, ⟨1, 2⟩, ⟨2, 4⟩, ⟨3, 6⟩, ⟨2, 6⟩, ⟨1, 4⟩, ⟨2, 6⟩]
    diff := [(4, 3, 1), (5, 2, -1), (6, 3, -1)] }

def bar_cp2_trunc_d1_1_cert : ZigZagCert :=
  { page := 1
    p := 2
    x := [0,0,1,0,0,0,0]
    y := [0,0,0,0,0,-1,0]
    z := [0,0,1,0,0,0,0] }

theorem cert_bar_cp2_trunc_d1_1 : verifyZigZag bar_cp2_trunc_complex bar_cp2_trunc_d1_1_cert = true := by
  decide

def bar_cp2_trunc_d1_2_cert : ZigZagCert :=
  { page := 1
    p := 3
    x := [0,0,0,1,0,0,0]
    y := [0,0,0,0,1,0,-1]
    z := [0,0,0,1,0,0,0] }

theorem cert_bar_cp2_trunc_d1_2 : verifyZigZag bar_cp2_trunc_complex bar_cp2_trunc_d1_2_cert = true := by
  decide


/- Certificat auto-genere par SSM.Spectral (Bar_Massey(Z, A_Massey, Z) [Massey sector]) -/
def bar_massey_d2_complex : FiniteFilteredComplex :=
  { gens := [⟨0, 0⟩, ⟨1, 4⟩, ⟨2, 3⟩, ⟨2, 3⟩, ⟨2, 4⟩, ⟨2, 4⟩, ⟨3, 3⟩]
    diff := [(2, 6, 1), (3, 6, 1), (2, 4, -1), (1, 4, 1), (3, 5, -1)] }

def bar_massey_d2_d2_1_cert : ZigZagCert :=
  { page := 2
    p := 3
    x := [0,0,0,0,0,0,1]
    y := [0,1,0,0,0,0,0]
    z := [0,0,0,0,1,1,1] }

theorem cert_bar_massey_d2_d2_1 : verifyZigZag bar_massey_d2_complex bar_massey_d2_d2_1_cert = true := by
  decide


end EffectiveHomology.Certificates.CertBarEM
