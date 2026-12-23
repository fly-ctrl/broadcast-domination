import Broadcast.Dual
import Broadcast.Pay33
import Broadcast.Align33
import Broadcast.Check33

/-! Unrestricted exact value in Theorem B. -/
namespace Broadcast.Grid
open Broadcast.Branch Broadcast.D33

theorem lower33 : (3:ℝ)/17 ≤ delta 3 3 := by
  have h := certified (W := 169728) (by decide) receiver_alignment node_bounds
    flow_alignment pay_proof branch_proof mod17.1
  norm_num at h ⊢
  exact h

theorem exact33 : delta 3 3 = 3/17 := le_antisymm upper33 lower33

end Broadcast.Grid
