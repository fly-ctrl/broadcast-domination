import Broadcast.EdgePath

namespace Broadcast.Board.EdgeCost
set_option maxHeartbeats 9000000
set_option maxRecDepth 7000
set_option Elab.async false

private theorem p0 : Claim 3 0 4 0 := by apply leaf; decide +kernel
private theorem p1 : Claim 3 0 4 1 := by apply leaf; decide +kernel
private theorem p2 : Claim 3 0 3 1 := by apply leaf; decide +kernel
private theorem p3 : Claim 3 0 4 4 := by apply leaf; decide +kernel
private theorem p4 : Claim 3 0 4 5 := by apply leaf; decide +kernel
private theorem p5 : Claim 3 0 3 3 := by apply leaf; decide +kernel
private theorem p6 : Claim 3 0 5 16 := by apply leaf; decide +kernel
private theorem p7 : Claim 3 0 5 17 := by apply leaf; decide +kernel
private theorem p8 : Claim 3 0 4 9 := by apply leaf; decide +kernel
private theorem p9 : Claim 3 0 3 5 := by apply leaf; decide +kernel
private theorem p10 : Claim 3 0 4 12 := by apply leaf; decide +kernel
private theorem p11 : Claim 3 0 4 13 := by apply leaf; decide +kernel
private theorem p12 : Claim 3 0 3 7 := by apply leaf; decide +kernel
theorem depth30 : task 3 0 :=
  (branch 0 0 (branch 1 0 (branch 2 0 (branch 3 0 p0 p1) p2) (branch 2 1 (branch 3 2 p3 p4) p5)) (branch 1 1 (branch 2 2 (branch 3 4 (branch 4 8 p6 p7) p8) p9) (branch 2 3 (branch 3 6 p10 p11) p12)))

end Broadcast.Board.EdgeCost
