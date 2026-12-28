/-
  Auto-generated SSM (Serre-Schoen Machine) Lean 4 Certificate
  Space  : M(Z/3,3)
  Groups : pi_3 = Z/3, pi_4 = 0, pi_5 = 0, pi_6 = Z/3 + Z/3
  Verified by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide).
-/
import EffectiveHomology.CertSNF

open EffectiveHomology.CertSNF

namespace EffectiveHomology.Certificates

def cert_Moore_3_3_6 : WhiteheadCert :=
  { spaceName := "M(Z/3,3)"
  , pLocal    := none
  , stages    :=
    [ { degree        := 3
      , dimPrev       := 0
      , dimCurr       := 2
      , dimNext       := 2
      , mOut          := []
      , mIn           := [[2, 1], [-1, 1]]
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
      , bMat          := [[2, 1], [-1, 1]]
      , snfIn         :=
          { rows := 2
          , cols := 2
          , mat  := [[2, 1], [-1, 1]]
          , u    := [[1, 0], [1, -1]]
          , uInv := [[1, 0], [1, -1]]
          , d    := [[1, 0], [0, 3]]
          , v    := [[0, 1], [1, -2]]
          , vInv := [[2, 1], [1, 0]]
          , diag := [1, 3]
          }
      , expectedGroup := [3]
      }
    , { degree        := 4
      , dimPrev       := 0
      , dimCurr       := 1
      , dimNext       := 2
      , mOut          := []
      , mIn           := [[-9, 2]]
      , snfOut        :=
          { rows := 0
          , cols := 1
          , mat  := []
          , u    := []
          , uInv := []
          , d    := []
          , v    := [[1]]
          , vInv := [[1]]
          , diag := []
          }
      , dimZ          := 1
      , kerProj       := [[1]]
      , bMat          := [[-9, 2]]
      , snfIn         :=
          { rows := 1
          , cols := 2
          , mat  := [[-9, 2]]
          , u    := [[-1]]
          , uInv := [[-1]]
          , d    := [[1, 0]]
          , v    := [[1, 2], [4, 9]]
          , vInv := [[9, -2], [-4, 1]]
          , diag := [1]
          }
      , expectedGroup := []
      }
    , { degree        := 5
      , dimPrev       := 1
      , dimCurr       := 2
      , dimNext       := 3
      , mOut          := [[-9, 2]]
      , mIn           := [[0, -2, 0], [0, -9, 0]]
      , snfOut        :=
          { rows := 1
          , cols := 2
          , mat  := [[-9, 2]]
          , u    := [[-1]]
          , uInv := [[-1]]
          , d    := [[1, 0]]
          , v    := [[1, 2], [4, 9]]
          , vInv := [[9, -2], [-4, 1]]
          , diag := [1]
          }
      , dimZ          := 1
      , kerProj       := [[-4, 1]]
      , bMat          := [[0, -1, 0]]
      , snfIn         :=
          { rows := 1
          , cols := 3
          , mat  := [[0, -1, 0]]
          , u    := [[-1]]
          , uInv := [[-1]]
          , d    := [[1, 0, 0]]
          , v    := [[0, 1, 0], [1, 0, 0], [0, 0, 1]]
          , vInv := [[0, 1, 0], [1, 0, 0], [0, 0, 1]]
          , diag := [1]
          }
      , expectedGroup := []
      }
    , { degree        := 6
      , dimPrev       := 2
      , dimCurr       := 3
      , dimNext       := 8
      , mOut          := [[0, -2, 0], [0, -9, 0]]
      , mIn           := [[-9, -27, 0, -27, -27, 3, 6, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -3]]
      , snfOut        :=
          { rows := 2
          , cols := 3
          , mat  := [[0, -2, 0], [0, -9, 0]]
          , u    := [[4, -1], [-9, 2]]
          , uInv := [[-2, -1], [-9, -4]]
          , d    := [[1, 0, 0], [0, 0, 0]]
          , v    := [[0, 1, 0], [1, 0, 0], [0, 0, 1]]
          , vInv := [[0, 1, 0], [1, 0, 0], [0, 0, 1]]
          , diag := [1]
          }
      , dimZ          := 2
      , kerProj       := [[1, 0, 0], [0, 0, 1]]
      , bMat          := [[-9, -27, 0, -27, -27, 3, 6, 0], [0, 0, 0, 0, 0, 0, 0, -3]]
      , snfIn         :=
          { rows := 2
          , cols := 8
          , mat  := [[-9, -27, 0, -27, -27, 3, 6, 0], [0, 0, 0, 0, 0, 0, 0, -3]]
          , u    := [[1, 0], [0, -1]]
          , uInv := [[1, 0], [0, -1]]
          , d    := [[3, 0, 0, 0, 0, 0, 0, 0], [0, 3, 0, 0, 0, 0, 0, 0]]
          , v    := [[0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [1, 0, 0, 9, 9, 3, -2, 9], [0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0]]
          , vInv := [[-3, -9, 0, -9, -9, 1, 2, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0]]
          , diag := [3, 3]
          }
      , expectedGroup := [3, 3]
      }
    ]
  }

theorem cert_Moore_3_3_6_valid : cert_Moore_3_3_6.isValid = true := by
  decide

end EffectiveHomology.Certificates
