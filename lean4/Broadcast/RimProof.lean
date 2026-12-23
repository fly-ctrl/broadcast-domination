import Broadcast.RimTest

namespace Broadcast.Board.Rim

set_option maxHeartbeats 5200000
set_option maxRecDepth 4500
set_option Elab.async false

theorem all_corners (h l b : Bool) : ∀ s : Fin 17, Check h l b s.val := by
  cases h <;> cases l <;> cases b <;> decide +kernel

end Broadcast.Board.Rim
