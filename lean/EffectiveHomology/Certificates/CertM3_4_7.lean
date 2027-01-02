/-
  Auto-generated SSM (Serre-Schoen Machine) Lean 4 Certificate
  Space  : M(Z/3,4) (3-local)
  Groups : pi_4 = Z/3, pi_5 = 0, pi_6 = 0, pi_7 = Z/3 + Z/3
  Verified by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide).
-/
import EffectiveHomology.CertSNF

open EffectiveHomology.CertSNF

namespace EffectiveHomology.Certificates

def cert_Moore_3_4_7_3loc : WhiteheadCert :=
  { spaceName := "M(Z/3,4)"
  , pLocal    := some 3
  , stages    :=
    [ { degree        := 4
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
    , { degree        := 5
      , dimPrev       := 0
      , dimCurr       := 0
      , dimNext       := 0
      , mOut          := []
      , mIn           := []
      , snfOut        :=
          { rows := 0
          , cols := 0
          , mat  := []
          , u    := []
          , uInv := []
          , d    := []
          , v    := []
          , vInv := []
          , diag := []
          }
      , dimZ          := 0
      , kerProj       := []
      , bMat          := []
      , snfIn         :=
          { rows := 0
          , cols := 0
          , mat  := []
          , u    := []
          , uInv := []
          , d    := []
          , v    := []
          , vInv := []
          , diag := []
          }
      , expectedGroup := []
      }
    , { degree        := 6
      , dimPrev       := 0
      , dimCurr       := 0
      , dimNext       := 2
      , mOut          := []
      , mIn           := []
      , snfOut        :=
          { rows := 0
          , cols := 0
          , mat  := []
          , u    := []
          , uInv := []
          , d    := []
          , v    := []
          , vInv := []
          , diag := []
          }
      , dimZ          := 0
      , kerProj       := []
      , bMat          := []
      , snfIn         :=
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
      , expectedGroup := []
      }
    , { degree        := 7
      , dimPrev       := 0
      , dimCurr       := 2
      , dimNext       := 7
      , mOut          := []
      , mIn           := [[-3, 0, -3, 9, 27, 0, 0], [0, -9, 0, 0, 0, 0, 6]]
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
      , bMat          := [[-3, 0, -3, 9, 27, 0, 0], [0, -9, 0, 0, 0, 0, 6]]
      , snfIn         :=
          { rows := 2
          , cols := 7
          , mat  := [[-3, 0, -3, 9, 27, 0, 0], [0, -9, 0, 0, 0, 0, 6]]
          , u    := [[-1, 0], [0, -1]]
          , uInv := [[-1, 0], [0, -1]]
          , d    := [[3, 0, 0, 0, 0, 0, 0], [0, 3, 0, 0, 0, 0, 0]]
          , v    := [[1, 0, -1, 3, 9, 0, 0], [0, 1, 0, 0, 0, 0, 2], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 3]]
          , vInv := [[1, 0, 1, -3, -9, 0, 0], [0, 3, 0, 0, 0, 0, -2], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0, 1]]
          , diag := [3, 3]
          }
      , expectedGroup := [3, 3]
      }
    ]
  }

theorem cert_Moore_3_4_7_3loc_valid : cert_Moore_3_4_7_3loc.isValid = true := by
  decide

end EffectiveHomology.Certificates
