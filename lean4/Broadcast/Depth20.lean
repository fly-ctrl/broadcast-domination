import Broadcast.EdgePath

namespace Broadcast.Board.EdgeCost
set_option maxHeartbeats 9000000
set_option maxRecDepth 7000
set_option Elab.async false

private theorem p0 : Claim 2 0 2 0 := by apply leaf; decide +kernel
private theorem p1 : Claim 2 0 3 2 := by apply leaf; decide +kernel
private theorem p2 : Claim 2 0 3 3 := by apply leaf; decide +kernel
private theorem p3 : Claim 2 0 2 2 := by apply leaf; decide +kernel
private theorem p4 : Claim 2 0 2 3 := by apply leaf; decide +kernel
theorem depth20 : task 2 0 :=
  (branch 0 0 (branch 1 0 p0 (branch 2 1 p1 p2)) (branch 1 1 p3 p4))

end Broadcast.Board.EdgeCost
