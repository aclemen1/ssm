/-
  Auto-generated SSM (Serre-Schoen Machine) Lean 4 Certificate
  Space  : (S^2 v S^2)
  Groups : pi_2 = Z + Z, pi_3 = Z + Z + Z, pi_4 = Z/2 + Z/2 + Z/2 + Z + Z
  Verified by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide).
-/
import EffectiveHomology.CertSNF

open EffectiveHomology.CertSNF

namespace EffectiveHomology.Certificates

def cert_S2vS2_2_4 : WhiteheadCert :=
  { spaceName := "(S^2 v S^2)"
  , pLocal    := none
  , stages    :=
    [ { degree        := 2
      , dimPrev       := 0
      , dimCurr       := 2
      , dimNext       := 0
      , mOut          := []
      , mIn           := [[], []]
      , snfOut        :=
          { rows := 0
          , cols := 2
          , mat  := []
          , u    := []
          , uInv := []
          , d    := []
          , v    := [[1, 0], [0, 1]]
          , vInv := [[1, 0], [0, 1]]
          , diag := []
          }
      , dimZ          := 2
      , kerProj       := [[1, 0], [0, 1]]
      , bMat          := [[], []]
      , snfIn         :=
          { rows := 2
          , cols := 0
          , mat  := [[], []]
          , u    := [[1, 0], [0, 1]]
          , uInv := [[1, 0], [0, 1]]
          , d    := [[], []]
          , v    := []
          , vInv := []
          , diag := []
          }
      , expectedGroup := [0, 0]
      }
    , { degree        := 3
      , dimPrev       := 0
      , dimCurr       := 3
      , dimNext       := 2
      , mOut          := []
      , mIn           := [[0, 0], [0, 0], [0, 0]]
      , snfOut        :=
          { rows := 0
          , cols := 3
          , mat  := []
          , u    := []
          , uInv := []
          , d    := []
          , v    := [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
          , vInv := [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
          , diag := []
          }
      , dimZ          := 3
      , kerProj       := [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
      , bMat          := [[0, 0], [0, 0], [0, 0]]
      , snfIn         :=
          { rows := 3
          , cols := 2
          , mat  := [[0, 0], [0, 0], [0, 0]]
          , u    := [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
          , uInv := [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
          , d    := [[0, 0], [0, 0], [0, 0]]
          , v    := [[1, 0], [0, 1]]
          , vInv := [[1, 0], [0, 1]]
          , diag := []
          }
      , expectedGroup := [0, 0, 0]
      }
    , { degree        := 4
      , dimPrev       := 0
      , dimCurr       := 5
      , dimNext       := 6
      , mOut          := []
      , mIn           := [[2, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0], [0, 0, 0, 2, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]
      , snfOut        :=
          { rows := 0
          , cols := 5
          , mat  := []
          , u    := []
          , uInv := []
          , d    := []
          , v    := [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]
          , vInv := [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]
          , diag := []
          }
      , dimZ          := 5
      , kerProj       := [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]
      , bMat          := [[2, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0], [0, 0, 0, 2, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]
      , snfIn         :=
          { rows := 5
          , cols := 6
          , mat  := [[2, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0], [0, 0, 0, 2, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]
          , u    := [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]
          , uInv := [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]
          , d    := [[2, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]
          , v    := [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]
          , vInv := [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]
          , diag := [2, 2, 2]
          }
      , expectedGroup := [2, 2, 2, 0, 0]
      }
    ]
  }

theorem cert_S2vS2_2_4_valid : cert_S2vS2_2_4.isValid = true := by
  decide

end EffectiveHomology.Certificates
