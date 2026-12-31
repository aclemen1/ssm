/-
  EffectiveHomology.Certificates.CertSpectralPostnikov
  Certificats noyau pur Lean 4 (decide) des differentielles de Serre d_2, d_3, d_4, d_5
  extraites ab initio par BPL filtre sur les fibrations simpliciales et tours de Postnikov :
  - Hopf S^1 -> S^3 -> S^2 (d_2)
  - Whitehead K(Z,2) -> X_4(S^3) -> S^3 (d_3 avec facteur x2 -> pi_4(S^3) = Z/2)
  - Postnikov P_3(S^2) = K(Z,2) x_{k_3} K(Z,3) (d_4)
  - Postnikov tordu P_3(3*iota_2^2) (d_4 = x3 -> H_3 = Z/3)
  - Postnikov P_4(S^3) = K(Z,3) x_{Sq^2} K(Z/2,4) (d_5)
  - Postnikov 3 etages P_5(S^3) = P_4(S^3) x_{k_5} K(Z/2,5) (d_6)
  - Postnikov 3 etages P_4(S^2) = P_3(S^2) x_{k_4} K(Z/2,4) (d_5)
  - Postnikov 4 etages P_5(S^2) = P_4(S^2) x_{k_5} K(Z/2,5) (d_6)
  0 sorry, 0 axiom, 0 native_decide.
-/
import EffectiveHomology.FilteredSpectral

namespace EffectiveHomology.Certificates.CertSpectralPostnikov
open EffectiveHomology.FilteredSpectral

/- Certificat auto-genere par SSM.Spectral (Serre(K(Z,1) -> S^3 -> S^2)) -/
def serre_hopf_s2_complex : FiniteFilteredComplex :=
  { gens := [⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨2, 1⟩]
    diff := [(1, 2, 1)] }

def serre_hopf_s2_d2_1_cert : ZigZagCert :=
  { page := 2
    p := 2
    x := [0,0,1,0]
    y := [0,1,0,0]
    z := [0,0,1,0] }

theorem cert_serre_hopf_s2_d2_1 : verifyZigZag serre_hopf_s2_complex serre_hopf_s2_d2_1_cert = true := by
  decide


/- Certificat auto-genere par SSM.Spectral (Serre(K(Z,2) -> X_4(S^3) -> S^3)) -/
def serre_x4_s3_complex : FiniteFilteredComplex :=
  { gens := [⟨0, 0⟩, ⟨0, 2⟩, ⟨3, 0⟩, ⟨0, 4⟩, ⟨3, 2⟩]
    diff := [(1, 2, 1), (3, 4, 2)] }

def serre_x4_s3_d3_1_cert : ZigZagCert :=
  { page := 3
    p := 3
    x := [0,0,1,0,0]
    y := [0,1,0,0,0]
    z := [0,0,1,0,0] }

theorem cert_serre_x4_s3_d3_1 : verifyZigZag serre_x4_s3_complex serre_x4_s3_d3_1_cert = true := by
  decide

def serre_x4_s3_d3_2_cert : ZigZagCert :=
  { page := 3
    p := 3
    x := [0,0,0,0,1]
    y := [0,0,0,2,0]
    z := [0,0,0,0,1] }

theorem cert_serre_x4_s3_d3_2 : verifyZigZag serre_x4_s3_complex serre_x4_s3_d3_2_cert = true := by
  decide


/- Certificat auto-genere par SSM.Spectral (Serre(K(Z,3) -> P_3(S^2) -> K(Z,2))) -/
def postnikov_p3_s2_complex : FiniteFilteredComplex :=
  { gens := [⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨4, 0⟩, ⟨0, 5⟩, ⟨2, 3⟩, ⟨0, 6⟩, ⟨6, 0⟩]
    diff := [(2, 3, 1), (4, 6, -2), (4, 7, 2), (5, 7, 1)] }

def postnikov_p3_s2_d4_1_cert : ZigZagCert :=
  { page := 4
    p := 4
    x := [0,0,0,1,0,0,0,0]
    y := [0,0,1,0,0,0,0,0]
    z := [0,0,0,1,0,0,0,0] }

theorem cert_postnikov_p3_s2_d4_1 : verifyZigZag postnikov_p3_s2_complex postnikov_p3_s2_d4_1_cert = true := by
  decide

def postnikov_p3_s2_d4_2_cert : ZigZagCert :=
  { page := 4
    p := 6
    x := [0,0,0,0,0,0,0,1]
    y := [0,0,0,0,0,1,0,0]
    z := [0,0,0,0,0,0,0,1] }

theorem cert_postnikov_p3_s2_d4_2 : verifyZigZag postnikov_p3_s2_complex postnikov_p3_s2_d4_2_cert = true := by
  decide


/- Certificat auto-genere par SSM.Spectral (Serre(K(Z,3) -> P_3(3*iota_2^2) -> K(Z,2))) -/
def postnikov_p3_s2_twist3_complex : FiniteFilteredComplex :=
  { gens := [⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨4, 0⟩, ⟨0, 5⟩, ⟨2, 3⟩]
    diff := [(2, 3, 3)] }

def postnikov_p3_s2_twist3_d4_1_cert : ZigZagCert :=
  { page := 4
    p := 4
    x := [0,0,0,1,0,0]
    y := [0,0,3,0,0,0]
    z := [0,0,0,1,0,0] }

theorem cert_postnikov_p3_s2_twist3_d4_1 : verifyZigZag postnikov_p3_s2_twist3_complex postnikov_p3_s2_twist3_d4_1_cert = true := by
  decide


/- Certificat auto-genere par SSM.Spectral (Serre(K(Z/2,4) -> P_4(S^3) -> K(Z,3))) -/
def postnikov_p4_s3_complex : FiniteFilteredComplex :=
  { gens := [⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 4⟩, ⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩]
    diff := [(2, 3, -2), (2, 4, 1), (3, 6, -1), (4, 6, -2)] }

def postnikov_p4_s3_d1_1_cert : ZigZagCert :=
  { page := 1
    p := 6
    x := [0,0,0,0,0,0,1]
    y := [0,0,0,0,-2,0,0]
    z := [0,0,0,0,0,0,1] }

theorem cert_postnikov_p4_s3_d1_1 : verifyZigZag postnikov_p4_s3_complex postnikov_p4_s3_d1_1_cert = true := by
  decide

def postnikov_p4_s3_d5_2_cert : ZigZagCert :=
  { page := 5
    p := 5
    x := [0,0,0,0,-1,0,0]
    y := [0,0,-1,0,0,0,0]
    z := [0,0,0,0,-1,0,0] }

theorem cert_postnikov_p4_s3_d5_2 : verifyZigZag postnikov_p4_s3_complex postnikov_p4_s3_d5_2_cert = true := by
  decide


/- Certificat auto-genere par SSM.Spectral (Serre(K(Z/2,5) -> P_5(S^3) -> P_4(S^3))) -/
def postnikov_p5_s3_complex : FiniteFilteredComplex :=
  { gens := [⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨6, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩]
    diff := [(2, 3, 2), (2, 4, 1), (3, 6, -1), (4, 6, 2)] }

def postnikov_p5_s3_d1_1_cert : ZigZagCert :=
  { page := 1
    p := 7
    x := [0,0,0,0,0,0,1,0,0]
    y := [0,0,0,0,2,0,0,0,0]
    z := [0,0,0,0,0,0,1,0,0] }

theorem cert_postnikov_p5_s3_d1_1 : verifyZigZag postnikov_p5_s3_complex postnikov_p5_s3_d1_1_cert = true := by
  decide

def postnikov_p5_s3_d6_2_cert : ZigZagCert :=
  { page := 6
    p := 6
    x := [0,0,0,0,1,0,0,0,0]
    y := [0,0,1,0,0,0,0,0,0]
    z := [0,0,0,0,1,0,0,0,0] }

theorem cert_postnikov_p5_s3_d6_2 : verifyZigZag postnikov_p5_s3_complex postnikov_p5_s3_d6_2_cert = true := by
  decide


/- Certificat auto-genere par SSM.Spectral (Serre(K(Z/2,4) -> P_4(S^2) -> P_3(S^2))) -/
def postnikov_p4_s2_complex : FiniteFilteredComplex :=
  { gens := [⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 6⟩, ⟨2, 4⟩, ⟨6, 0⟩]
    diff := [(2, 3, -2), (2, 4, 1), (3, 7, -1), (4, 7, -2)] }

def postnikov_p4_s2_d1_1_cert : ZigZagCert :=
  { page := 1
    p := 6
    x := [0,0,0,0,0,0,0,1]
    y := [0,0,0,0,-2,0,0,0]
    z := [0,0,0,0,0,0,0,1] }

theorem cert_postnikov_p4_s2_d1_1 : verifyZigZag postnikov_p4_s2_complex postnikov_p4_s2_d1_1_cert = true := by
  decide

def postnikov_p4_s2_d5_2_cert : ZigZagCert :=
  { page := 5
    p := 5
    x := [0,0,0,0,-1,0,0,0]
    y := [0,0,-1,0,0,0,0,0]
    z := [0,0,0,0,-1,0,0,0] }

theorem cert_postnikov_p4_s2_d5_2 : verifyZigZag postnikov_p4_s2_complex postnikov_p4_s2_d5_2_cert = true := by
  decide


/- Certificat auto-genere par SSM.Spectral (Serre(K(Z/2,5) -> P_5(S^2) -> P_4(S^2))) -/
def postnikov_p5_s2_complex : FiniteFilteredComplex :=
  { gens := [⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨6, 0⟩, ⟨0, 7⟩, ⟨2, 5⟩, ⟨7, 0⟩, ⟨7, 0⟩]
    diff := [(2, 3, 2), (2, 4, 1), (3, 7, -1), (4, 7, 2)] }

def postnikov_p5_s2_d1_1_cert : ZigZagCert :=
  { page := 1
    p := 7
    x := [0,0,0,0,0,0,0,1,0]
    y := [0,0,0,0,2,0,0,0,0]
    z := [0,0,0,0,0,0,0,1,0] }

theorem cert_postnikov_p5_s2_d1_1 : verifyZigZag postnikov_p5_s2_complex postnikov_p5_s2_d1_1_cert = true := by
  decide

def postnikov_p5_s2_d6_2_cert : ZigZagCert :=
  { page := 6
    p := 6
    x := [0,0,0,0,1,0,0,0,0]
    y := [0,0,1,0,0,0,0,0,0]
    z := [0,0,0,0,1,0,0,0,0] }

theorem cert_postnikov_p5_s2_d6_2 : verifyZigZag postnikov_p5_s2_complex postnikov_p5_s2_d6_2_cert = true := by
  decide


end EffectiveHomology.Certificates.CertSpectralPostnikov
