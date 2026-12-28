/-
  Auto-generated SSM (Serre-Schoen Machine) Lean 4 Certificate
  Space  : S^2
  Groups : pi_2 = Z, pi_3 = Z, pi_4 = Z/2, pi_5 = Z/2, pi_6 = Z/12
  Verified by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide).
-/
import EffectiveHomology.CertSNF

open EffectiveHomology.CertSNF

namespace EffectiveHomology.Certificates

def cert_S2_2_6 : WhiteheadCert :=
  { spaceName := "S^2"
  , pLocal    := none
  , stages    :=
    [ { degree        := 2
      , dimPrev       := 0
      , dimCurr       := 1
      , dimNext       := 0
      , mOut          := []
      , mIn           := [[]]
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
      , bMat          := [[]]
      , snfIn         :=
          { rows := 1
          , cols := 0
          , mat  := [[]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[]]
          , v    := []
          , vInv := []
          , diag := []
          }
      , expectedGroup := [0]
      }
    , { degree        := 3
      , dimPrev       := 0
      , dimCurr       := 1
      , dimNext       := 0
      , mOut          := []
      , mIn           := [[]]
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
      , bMat          := [[]]
      , snfIn         :=
          { rows := 1
          , cols := 0
          , mat  := [[]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[]]
          , v    := []
          , vInv := []
          , diag := []
          }
      , expectedGroup := [0]
      }
    , { degree        := 4
      , dimPrev       := 0
      , dimCurr       := 1
      , dimNext       := 1
      , mOut          := []
      , mIn           := [[2]]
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
      , bMat          := [[2]]
      , snfIn         :=
          { rows := 1
          , cols := 1
          , mat  := [[2]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[2]]
          , v    := [[1]]
          , vInv := [[1]]
          , diag := [2]
          }
      , expectedGroup := [2]
      }
    , { degree        := 5
      , dimPrev       := 0
      , dimCurr       := 1
      , dimNext       := 2
      , mOut          := []
      , mIn           := [[4, 2]]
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
      , bMat          := [[4, 2]]
      , snfIn         :=
          { rows := 1
          , cols := 2
          , mat  := [[4, 2]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[2, 0]]
          , v    := [[0, 1], [1, -2]]
          , vInv := [[2, 1], [1, 0]]
          , diag := [2]
          }
      , expectedGroup := [2]
      }
    , { degree        := 6
      , dimPrev       := 2
      , dimCurr       := 3
      , dimNext       := 10
      , mOut          := [[0, 2, 1], [0, 4, 2]]
      , mIn           := [[2, -4, -4, 8, 0, 2, 3, -2, 0, 2], [0, 0, 0, 0, 0, 0, 6, 0, 0, 0], [0, 0, 0, 0, 0, 0, -12, 0, 0, 0]]
      , snfOut        :=
          { rows := 2
          , cols := 3
          , mat  := [[0, 2, 1], [0, 4, 2]]
          , u    := [[1, 0], [-2, 1]]
          , uInv := [[1, 0], [2, 1]]
          , d    := [[1, 0, 0], [0, 0, 0]]
          , v    := [[0, 0, 1], [0, 1, 0], [1, -2, 0]]
          , vInv := [[0, 2, 1], [0, 1, 0], [1, 0, 0]]
          , diag := [1]
          }
      , dimZ          := 2
      , kerProj       := [[0, 1, 0], [1, 0, 0]]
      , bMat          := [[0, 0, 0, 0, 0, 0, 6, 0, 0, 0], [2, -4, -4, 8, 0, 2, 3, -2, 0, 2]]
      , snfIn         :=
          { rows := 2
          , cols := 10
          , mat  := [[0, 0, 0, 0, 0, 0, 6, 0, 0, 0], [2, -4, -4, 8, 0, 2, 3, -2, 0, 2]]
          , u    := [[0, 1], [-1, 6]]
          , uInv := [[6, -1], [1, 0]]
          , d    := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 12, 0, 0, 0, 0, 0, 0, 0, 0]]
          , v    := [[-1, 3, 2, -4, 0, -1, 2, 1, 0, -1], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [1, -2, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
          , vInv := [[2, -4, -4, 8, 0, 2, 3, -2, 0, 2], [1, -2, -2, 4, 0, 1, 1, -1, 0, 1], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
          , diag := [1, 12]
          }
      , expectedGroup := [12]
      }
    ]
  }

theorem cert_S2_2_6_valid : cert_S2_2_6.isValid = true := by
  decide

end EffectiveHomology.Certificates
