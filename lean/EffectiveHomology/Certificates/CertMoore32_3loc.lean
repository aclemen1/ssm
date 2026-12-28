/-
  Auto-generated SSM (Serre-Schoen Machine) Lean 4 Certificate
  Space  : M(Z/3,2) (3-local)
  Groups : pi_2 = Z/3, pi_3 = Z/6, pi_4 = 0, pi_5 = Z/9, pi_6 = Z/3 + Z/6 + Z/6
  Verified by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide).
-/
import EffectiveHomology.CertSNF

open EffectiveHomology.CertSNF

namespace EffectiveHomology.Certificates

def cert_Moore_3_2_6 : WhiteheadCert :=
  { spaceName := "M(Z/3,2)"
  , pLocal    := some 3
  , stages    :=
    [ { degree        := 2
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
    , { degree        := 3
      , dimPrev       := 0
      , dimCurr       := 1
      , dimNext       := 1
      , mOut          := []
      , mIn           := [[6]]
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
      , bMat          := [[6]]
      , snfIn         :=
          { rows := 1
          , cols := 1
          , mat  := [[6]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[6]]
          , v    := [[1]]
          , vInv := [[1]]
          , diag := [6]
          }
      , expectedGroup := [6]
      }
    , { degree        := 4
      , dimPrev       := 0
      , dimCurr       := 0
      , dimNext       := 1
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
          , cols := 1
          , mat  := []
          , u    := []
          , uInv := []
          , d    := []
          , v    := [[1]]
          , vInv := [[1]]
          , diag := []
          }
      , expectedGroup := []
      }
    , { degree        := 5
      , dimPrev       := 0
      , dimCurr       := 1
      , dimNext       := 4
      , mOut          := []
      , mIn           := [[0, 0, -9, 9]]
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
      , bMat          := [[0, 0, -9, 9]]
      , snfIn         :=
          { rows := 1
          , cols := 4
          , mat  := [[0, 0, -9, 9]]
          , u    := [[-1]]
          , uInv := [[-1]]
          , d    := [[9, 0, 0, 0]]
          , v    := [[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 1], [0, 0, 0, 1]]
          , vInv := [[0, 0, 1, -1], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]]
          , diag := [9]
          }
      , expectedGroup := [9]
      }
    , { degree        := 6
      , dimPrev       := 2
      , dimCurr       := 4
      , dimNext       := 10
      , mOut          := [[0, 0, -8, 8], [0, 0, -9, 9]]
      , mIn           := [[0, -18, -54, 6, 0, 18, 0, -18, 72, -306], [0, 0, 0, 0, -6, 0, 0, -3, -6, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -6], [0, 0, 0, 0, 0, 0, 0, 0, 0, -6]]
      , snfOut        :=
          { rows := 2
          , cols := 4
          , mat  := [[0, 0, -8, 8], [0, 0, -9, 9]]
          , u    := [[1, -1], [-9, 8]]
          , uInv := [[-8, -1], [-9, -1]]
          , d    := [[1, 0, 0, 0], [0, 0, 0, 0]]
          , v    := [[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 1], [0, 0, 0, 1]]
          , vInv := [[0, 0, 1, -1], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]]
          , diag := [1]
          }
      , dimZ          := 3
      , kerProj       := [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]]
      , bMat          := [[0, 0, 0, 0, -6, 0, 0, -3, -6, 0], [0, -18, -54, 6, 0, 18, 0, -18, 72, -306], [0, 0, 0, 0, 0, 0, 0, 0, 0, -6]]
      , snfIn         :=
          { rows := 3
          , cols := 10
          , mat  := [[0, 0, 0, 0, -6, 0, 0, -3, -6, 0], [0, -18, -54, 6, 0, 18, 0, -18, 72, -306], [0, 0, 0, 0, 0, 0, 0, 0, 0, -6]]
          , u    := [[-1, 0, 0], [-6, 1, 0], [0, 0, -1]]
          , uInv := [[-1, 0, 0], [-6, 1, 0], [0, 0, -1]]
          , d    := [[3, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 6, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 6, 0, 0, 0, 0, 0, 0, 0]]
          , v    := [[0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 1, 51, 3, -6, -3, 0, 0, -18, 9], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [1, 0, 0, 0, -2, 0, 0, 0, -2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0]]
          , vInv := [[0, 0, 0, 0, 2, 0, 0, 1, 2, 0], [0, -3, -9, 1, 6, 3, 0, 0, 18, -51], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0]]
          , diag := [3, 6, 6]
          }
      , expectedGroup := [3, 6, 6]
      }
    ]
  }

theorem cert_Moore_3_2_6_valid : cert_Moore_3_2_6.isValid = true := by
  decide

end EffectiveHomology.Certificates
