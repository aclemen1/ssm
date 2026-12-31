/-
  EffectiveHomology.Certificates.CertHigherGroupAnomaly
  Certificats noyau pur Lean 4 (decide) pour les 2-groupes et 3-groupes :
  - 2-groupe discret de Kapustin-Thorngren K(Z/2,1) x_{x^3} K(Z/2,2) (transgression Serre d_3)
  - Bordisme Spin AHSS de B G^(2)_Hopf = P_3(S^2) et B G^(2)_{Z/2}
  0 sorry, 0 axiom, 0 native_decide.
-/
import EffectiveHomology.FilteredSpectral

namespace EffectiveHomology.Certificates.CertHigherGroupAnomaly
open EffectiveHomology.FilteredSpectral

/- Certificat auto-genere par SSM.Spectral (Serre(K(Z/2,2) -> B G^(2)_{Z/2} -> K(Z/2,1))) -/
def twogroup_z2_serre_complex : FiniteFilteredComplex :=
  { gens := [⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨1, 2⟩, ⟨3, 0⟩, ⟨0, 4⟩, ⟨1, 3⟩, ⟨2, 2⟩, ⟨4, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨1, 4⟩, ⟨2, 3⟩, ⟨3, 2⟩, ⟨5, 0⟩]
    diff := [(1, 3, 2), (2, 4, -2), (2, 6, 1), (5, 8, 2), (5, 9, 2), (4, 10, 1), (5, 10, 1), (6, 10, 2), (7, 11, -4), (7, 12, -4), (8, 14, 2), (9, 14, -2), (7, 15, 2), (7, 16, 3), (8, 16, -1), (9, 16, 1)] }

def twogroup_z2_serre_d1_1_cert : ZigZagCert :=
  { page := 1
    p := 2
    x := [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
    y := [0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
    z := [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0] }

theorem cert_twogroup_z2_serre_d1_1 : verifyZigZag twogroup_z2_serre_complex twogroup_z2_serre_d1_1_cert = true := by
  decide

def twogroup_z2_serre_d1_2_cert : ZigZagCert :=
  { page := 1
    p := 4
    x := [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0]
    y := [0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0]
    z := [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0] }

theorem cert_twogroup_z2_serre_d1_2 : verifyZigZag twogroup_z2_serre_complex twogroup_z2_serre_d1_2_cert = true := by
  decide

def twogroup_z2_serre_d3_3_cert : ZigZagCert :=
  { page := 3
    p := 3
    x := [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]
    y := [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
    z := [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0] }

theorem cert_twogroup_z2_serre_d3_3 : verifyZigZag twogroup_z2_serre_complex twogroup_z2_serre_d3_3_cert = true := by
  decide

def twogroup_z2_serre_d3_4_cert : ZigZagCert :=
  { page := 3
    p := 3
    x := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0]
    y := [0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0]
    z := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] }

theorem cert_twogroup_z2_serre_d3_4 : verifyZigZag twogroup_z2_serre_complex twogroup_z2_serre_d3_4_cert = true := by
  decide

def twogroup_z2_serre_d3_5_cert : ZigZagCert :=
  { page := 3
    p := 5
    x := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
    y := [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
    z := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] }

theorem cert_twogroup_z2_serre_d3_5 : verifyZigZag twogroup_z2_serre_complex twogroup_z2_serre_d3_5_cert = true := by
  decide


/- Certificat auto-genere par SSM.Spectral (Omega^Spin(B G^(2)_Hopf = P_3(S^2))) -/
def twogroup_hopf_spin_complex : FiniteFilteredComplex :=
  { gens := [⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨2, 4⟩, ⟨5, 0⟩, ⟨5, 1⟩, ⟨5, 2⟩, ⟨5, 2⟩, ⟨5, 3⟩, ⟨5, 4⟩, ⟨6, 0⟩, ⟨6, 1⟩, ⟨6, 2⟩, ⟨6, 2⟩, ⟨6, 3⟩, ⟨6, 4⟩]
    diff := [(1, 2, 2), (3, 4, 2), (7, 8, -2), (9, 10, -2), (13, 14, 2), (15, 16, 2), (6, 12, -2), (7, 13, -2), (8, 14, -2), (9, 15, -2), (10, 16, -2), (11, 17, -2)] }

def twogroup_hopf_spin_d1_1_cert : ZigZagCert :=
  { page := 1
    p := 6
    x := [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0]
    y := [0,0,0,0,0,0,-2,0,0,0,0,0,0,0,0,0,0,0]
    z := [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0] }

theorem cert_twogroup_hopf_spin_d1_1 : verifyZigZag twogroup_hopf_spin_complex twogroup_hopf_spin_d1_1_cert = true := by
  decide


end EffectiveHomology.Certificates.CertHigherGroupAnomaly
