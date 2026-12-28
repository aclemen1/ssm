/-
  Auto-generated SSM (Serre-Schoen Machine) Lean 4 Certificate
  Space  : RP^4/RP^1
  Groups : pi_2 = Z, pi_3 = Z, pi_4 = Z/2 + Z/2, pi_5 = Z/2 + Z/2
  Verified by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide).
-/
import EffectiveHomology.CertSNF

open EffectiveHomology.CertSNF

namespace EffectiveHomology.Certificates

def cert_S0RP4_1_5 : WhiteheadCert :=
  { spaceName := "RP^4/RP^1"
  , pLocal    := none
  , stages    :=
    [ { degree        := 2
      , dimPrev       := 0
      , dimCurr       := 1
      , dimNext       := 1
      , mOut          := []
      , mIn           := [[0]]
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
      , bMat          := [[0]]
      , snfIn         :=
          { rows := 1
          , cols := 1
          , mat  := [[0]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[0]]
          , v    := [[1]]
          , vInv := [[1]]
          , diag := []
          }
      , expectedGroup := [0]
      }
    , { degree        := 3
      , dimPrev       := 0
      , dimCurr       := 1
      , dimNext       := 1
      , mOut          := []
      , mIn           := [[0]]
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
      , bMat          := [[0]]
      , snfIn         :=
          { rows := 1
          , cols := 1
          , mat  := [[0]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[0]]
          , v    := [[1]]
          , vInv := [[1]]
          , diag := []
          }
      , expectedGroup := [0]
      }
    , { degree        := 4
      , dimPrev       := 0
      , dimCurr       := 2
      , dimNext       := 2
      , mOut          := []
      , mIn           := [[2, -4], [0, 2]]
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
      , bMat          := [[2, -4], [0, 2]]
      , snfIn         :=
          { rows := 2
          , cols := 2
          , mat  := [[2, -4], [0, 2]]
          , u    := [[1, 0], [0, 1]]
          , uInv := [[1, 0], [0, 1]]
          , d    := [[2, 0], [0, 2]]
          , v    := [[1, 2], [0, 1]]
          , vInv := [[1, -2], [0, 1]]
          , diag := [2, 2]
          }
      , expectedGroup := [2, 2]
      }
    , { degree        := 5
      , dimPrev       := 2
      , dimCurr       := 3
      , dimNext       := 8
      , mOut          := [[0, 0, -1], [0, 0, 2]]
      , mIn           := [[-2, 4, 4, 0, 0, 0, 0, 0], [0, 0, 0, -2, 4, 4, 2, 0], [0, 0, 0, 0, 0, 0, 0, 0]]
      , snfOut        :=
          { rows := 2
          , cols := 3
          , mat  := [[0, 0, -1], [0, 0, 2]]
          , u    := [[-1, 0], [2, 1]]
          , uInv := [[-1, 0], [2, 1]]
          , d    := [[1, 0, 0], [0, 0, 0]]
          , v    := [[0, 0, 1], [0, 1, 0], [1, 0, 0]]
          , vInv := [[0, 0, 1], [0, 1, 0], [1, 0, 0]]
          , diag := [1]
          }
      , dimZ          := 2
      , kerProj       := [[0, 1, 0], [1, 0, 0]]
      , bMat          := [[0, 0, 0, -2, 4, 4, 2, 0], [-2, 4, 4, 0, 0, 0, 0, 0]]
      , snfIn         :=
          { rows := 2
          , cols := 8
          , mat  := [[0, 0, 0, -2, 4, 4, 2, 0], [-2, 4, 4, 0, 0, 0, 0, 0]]
          , u    := [[-1, 0], [0, -1]]
          , uInv := [[-1, 0], [0, -1]]
          , d    := [[2, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 0, 0]]
          , v    := [[0, 1, 2, 2, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 2, 2, 1, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1]]
          , vInv := [[0, 0, 0, 1, -2, -2, -1, 0], [1, -2, -2, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1]]
          , diag := [2, 2]
          }
      , expectedGroup := [2, 2]
      }
    ]
  }

theorem cert_S0RP4_1_5_valid : cert_S0RP4_1_5.isValid = true := by
  decide

end EffectiveHomology.Certificates
