import Broadcast.EdgePath

namespace Broadcast.Board.EdgeCost
set_option maxHeartbeats 9000000
set_option maxRecDepth 7000
set_option Elab.async false

private theorem p0 : Claim 2 1 4 0 := by apply leaf; decide +kernel
private theorem p1 : Claim 2 1 4 1 := by apply leaf; decide +kernel
private theorem p2 : Claim 2 1 3 1 := by apply leaf; decide +kernel
private theorem p3 : Claim 2 1 2 1 := by apply leaf; decide +kernel
private theorem p4 : Claim 2 1 1 1 := by apply leaf; decide +kernel
theorem depth21 : task 2 1 :=
  (branch 0 0 (branch 1 0 (branch 2 0 (branch 3 0 p0 p1) p2) p3) p4)

end Broadcast.Board.EdgeCost
