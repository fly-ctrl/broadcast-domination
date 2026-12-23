import Broadcast.EdgePath

namespace Broadcast.Board.EdgeCost
set_option maxHeartbeats 9000000
set_option maxRecDepth 7000
set_option Elab.async false

private theorem p0 : Claim 1 0 0 0 := by apply leaf; decide +kernel
theorem depth10 : task 1 0 :=
  p0

end Broadcast.Board.EdgeCost
