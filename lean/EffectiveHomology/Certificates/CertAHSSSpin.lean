/-
  EffectiveHomology.Certificates.CertAHSSSpin
  Certificats noyau pur Lean 4 (decide) des differentielles d_2 (Sq^2) et d_3 (eta^2)
  de la suite spectrale d'Atiyah-Hirzebruch pour le bordisme Spin :
  - CP^2 (d_2 = Sq^2)
  - X_2 = CP^2 cup_2 e^3 (d_2 = Sq^2, coherent avec SPTBordismCert.lean)
  - S^2 cup_{eta^2} e^5 (d_3 = eta^2 authentique)
  0 sorry, 0 axiom, 0 native_decide.
-/
import EffectiveHomology.FilteredSpectral

namespace EffectiveHomology.Certificates.CertAHSSSpin
open EffectiveHomology.FilteredSpectral

/- Certificat auto-genere par SSM.Spectral (AHSS_Spin(CP^2)) -/
def ahss_cp2_complex : FiniteFilteredComplex :=
  { gens := [⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨2, 4⟩, ⟨4, 0⟩, ⟨4, 1⟩, ⟨4, 2⟩, ⟨4, 2⟩, ⟨4, 3⟩, ⟨4, 4⟩]
    diff := [(1, 2, 2), (3, 4, 2), (7, 8, 2), (9, 10, 2), (1, 6, 1), (3, 7, 1), (4, 8, -1)] }

def ahss_cp2_d2_1_cert : ZigZagCert :=
  { page := 2
    p := 4
    x := [0,0,0,0,0,0,1,0,0,0,0,0]
    y := [0,1,0,0,0,0,0,0,0,0,0,0]
    z := [0,0,0,0,0,0,1,0,0,0,0,0] }

theorem cert_ahss_cp2_d2_1 : verifyZigZag ahss_cp2_complex ahss_cp2_d2_1_cert = true := by
  decide

def ahss_cp2_d2_2_cert : ZigZagCert :=
  { page := 2
    p := 4
    x := [0,0,0,0,0,0,0,1,0,0,0,0]
    y := [0,0,0,1,0,0,0,0,0,0,0,0]
    z := [0,0,0,0,0,0,0,1,0,0,0,0] }

theorem cert_ahss_cp2_d2_2 : verifyZigZag ahss_cp2_complex ahss_cp2_d2_2_cert = true := by
  decide


/- Certificat auto-genere par SSM.Spectral (AHSS_Spin(X_2 = CP^2 cup_2 e^3)) -/
def ahss_x2_complex : FiniteFilteredComplex :=
  { gens := [⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨2, 4⟩, ⟨3, 0⟩, ⟨3, 1⟩, ⟨3, 2⟩, ⟨3, 2⟩, ⟨3, 3⟩, ⟨3, 4⟩, ⟨4, 0⟩, ⟨4, 1⟩, ⟨4, 2⟩, ⟨4, 2⟩, ⟨4, 3⟩, ⟨4, 4⟩]
    diff := [(1, 2, 2), (3, 4, 2), (7, 8, -2), (9, 10, -2), (13, 14, 2), (15, 16, 2), (0, 6, 2), (1, 7, 2), (2, 8, 2), (3, 9, 2), (4, 10, 2), (5, 11, 2), (1, 12, 1), (3, 13, 1), (4, 14, -1)] }

def ahss_x2_d1_1_cert : ZigZagCert :=
  { page := 1
    p := 3
    x := [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0]
    y := [2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
    z := [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0] }

theorem cert_ahss_x2_d1_1 : verifyZigZag ahss_x2_complex ahss_x2_d1_1_cert = true := by
  decide

def ahss_x2_d1_2_cert : ZigZagCert :=
  { page := 1
    p := 3
    x := [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0]
    y := [0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0]
    z := [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0] }

theorem cert_ahss_x2_d1_2 : verifyZigZag ahss_x2_complex ahss_x2_d1_2_cert = true := by
  decide

def ahss_x2_d2_3_cert : ZigZagCert :=
  { page := 2
    p := 4
    x := [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0]
    y := [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
    z := [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0] }

theorem cert_ahss_x2_d2_3 : verifyZigZag ahss_x2_complex ahss_x2_d2_3_cert = true := by
  decide

def ahss_x2_d2_4_cert : ZigZagCert :=
  { page := 2
    p := 4
    x := [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0]
    y := [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
    z := [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0] }

theorem cert_ahss_x2_d2_4 : verifyZigZag ahss_x2_complex ahss_x2_d2_4_cert = true := by
  decide


/- Certificat auto-genere par SSM.Spectral (AHSS_Spin(S^2 cup_{eta^2} e^5)) -/
def ahss_s2_eta2_complex : FiniteFilteredComplex :=
  { gens := [⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨2, 4⟩, ⟨5, 0⟩, ⟨5, 1⟩, ⟨5, 2⟩, ⟨5, 2⟩, ⟨5, 3⟩, ⟨5, 4⟩]
    diff := [(1, 2, 2), (3, 4, 2), (7, 8, -2), (9, 10, -2), (3, 6, 1)] }

def ahss_s2_eta2_d3_1_cert : ZigZagCert :=
  { page := 3
    p := 5
    x := [0,0,0,0,0,0,1,0,0,0,0,0]
    y := [0,0,0,1,0,0,0,0,0,0,0,0]
    z := [0,0,0,0,0,0,1,0,0,0,0,0] }

theorem cert_ahss_s2_eta2_d3_1 : verifyZigZag ahss_s2_eta2_complex ahss_s2_eta2_d3_1_cert = true := by
  decide


end EffectiveHomology.Certificates.CertAHSSSpin
