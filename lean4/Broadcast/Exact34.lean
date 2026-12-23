import Broadcast.Dual
import Broadcast.Pay34
import Broadcast.Align34
import Broadcast.Check34

/-! Unrestricted exact value in Theorem B. -/
namespace Broadcast.Grid
open Broadcast.Branch Broadcast.D34

theorem lower34 : (2:ℝ)/9 ≤ delta 3 4 := by
  have h := certified (W := 45360) (by decide) receiver_alignment node_bounds
    flow_alignment pay_proof branch_proof mod9.1
  norm_num at h ⊢
  exact h

theorem exact34 : delta 3 4 = 2/9 := le_antisymm upper34 lower34

end Broadcast.Grid
