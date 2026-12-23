import Broadcast.EdgePath

namespace Broadcast.Board.EdgeCost
set_option maxHeartbeats 9000000
set_option maxRecDepth 7000
set_option Elab.async false

private theorem p0 : Claim 2 2 13 0 := by apply leaf; decide +kernel
private theorem p1 : Claim 2 2 13 1 := by apply leaf; decide +kernel
private theorem p2 : Claim 2 2 12 1 := by apply leaf; decide +kernel
private theorem p3 : Claim 2 2 11 1 := by apply leaf; decide +kernel
private theorem p4 : Claim 2 2 10 1 := by apply leaf; decide +kernel
private theorem p5 : Claim 2 2 9 1 := by apply leaf; decide +kernel
private theorem p6 : Claim 2 2 8 1 := by apply leaf; decide +kernel
private theorem p7 : Claim 2 2 7 1 := by apply leaf; decide +kernel
private theorem p8 : Claim 2 2 6 1 := by apply leaf; decide +kernel
private theorem p9 : Claim 2 2 6 2 := by apply leaf; decide +kernel
private theorem p10 : Claim 2 2 6 3 := by apply leaf; decide +kernel
private theorem p11 : Claim 2 2 4 1 := by apply leaf; decide +kernel
private theorem p12 : Claim 2 2 3 1 := by apply leaf; decide +kernel
private theorem p13 : Claim 2 2 2 1 := by apply leaf; decide +kernel
private theorem p14 : Claim 2 2 1 1 := by apply leaf; decide +kernel
theorem depth22 : task 2 2 :=
  (branch 0 0 (branch 1 0 (branch 2 0 (branch 3 0 (branch 4 0 (branch 5 0 (branch 6 0 (branch 7 0 (branch 8 0 (branch 9 0 (branch 10 0 (branch 11 0 (branch 12 0 p0 p1) p2) p3) p4) p5) p6) p7) p8) (branch 5 1 p9 p10)) p11) p12) p13) p14)

end Broadcast.Board.EdgeCost
