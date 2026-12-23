import Broadcast.EdgePath

namespace Broadcast.Board.EdgeCost
set_option maxHeartbeats 9000000
set_option maxRecDepth 7000
set_option Elab.async false

private theorem p0 : Claim 4 1 12 0 := by apply leaf; decide +kernel
private theorem p1 : Claim 4 1 12 1 := by apply leaf; decide +kernel
private theorem p2 : Claim 4 1 11 1 := by apply leaf; decide +kernel
private theorem p3 : Claim 4 1 10 1 := by apply leaf; decide +kernel
private theorem p4 : Claim 4 1 9 1 := by apply leaf; decide +kernel
private theorem p5 : Claim 4 1 8 1 := by apply leaf; decide +kernel
private theorem p6 : Claim 4 1 8 2 := by apply leaf; decide +kernel
private theorem p7 : Claim 4 1 8 3 := by apply leaf; decide +kernel
private theorem p8 : Claim 4 1 6 1 := by apply leaf; decide +kernel
private theorem p9 : Claim 4 1 7 4 := by apply leaf; decide +kernel
private theorem p10 : Claim 4 1 7 5 := by apply leaf; decide +kernel
private theorem p11 : Claim 4 1 6 3 := by apply leaf; decide +kernel
private theorem p12 : Claim 4 1 4 1 := by apply leaf; decide +kernel
private theorem p13 : Claim 4 1 4 2 := by apply leaf; decide +kernel
private theorem p14 : Claim 4 1 4 3 := by apply leaf; decide +kernel
private theorem p15 : Claim 4 1 2 1 := by apply leaf; decide +kernel
private theorem p16 : Claim 4 1 3 4 := by apply leaf; decide +kernel
private theorem p17 : Claim 4 1 3 5 := by apply leaf; decide +kernel
private theorem p18 : Claim 4 1 2 3 := by apply leaf; decide +kernel
theorem depth41 : task 4 1 :=
  (branch 0 0 (branch 1 0 (branch 2 0 (branch 3 0 (branch 4 0 (branch 5 0 (branch 6 0 (branch 7 0 (branch 8 0 (branch 9 0 (branch 10 0 (branch 11 0 p0 p1) p2) p3) p4) p5) (branch 7 1 p6 p7)) p8) (branch 5 1 (branch 6 2 p9 p10) p11)) p12) (branch 3 1 p13 p14)) p15) (branch 1 1 (branch 2 2 p16 p17) p18))

end Broadcast.Board.EdgeCost
