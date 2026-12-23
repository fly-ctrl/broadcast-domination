import Broadcast.EdgePath

namespace Broadcast.Board.EdgeCost
set_option maxHeartbeats 9000000
set_option maxRecDepth 7000
set_option Elab.async false

private theorem p0 : Claim 4 0 4 0 := by apply leaf; decide +kernel
private theorem p1 : Claim 4 0 4 1 := by apply leaf; decide +kernel
private theorem p2 : Claim 4 0 3 1 := by apply leaf; decide +kernel
private theorem p3 : Claim 4 0 5 8 := by apply leaf; decide +kernel
private theorem p4 : Claim 4 0 5 9 := by apply leaf; decide +kernel
private theorem p5 : Claim 4 0 4 5 := by apply leaf; decide +kernel
private theorem p6 : Claim 4 0 3 3 := by apply leaf; decide +kernel
private theorem p7 : Claim 4 0 5 16 := by apply leaf; decide +kernel
private theorem p8 : Claim 4 0 7 68 := by apply leaf; decide +kernel
private theorem p9 : Claim 4 0 7 69 := by apply leaf; decide +kernel
private theorem p10 : Claim 4 0 6 35 := by apply leaf; decide +kernel
private theorem p11 : Claim 4 0 4 9 := by apply leaf; decide +kernel
private theorem p12 : Claim 4 0 3 5 := by apply leaf; decide +kernel
private theorem p13 : Claim 4 0 4 12 := by apply leaf; decide +kernel
private theorem p14 : Claim 4 0 5 26 := by apply leaf; decide +kernel
private theorem p15 : Claim 4 0 5 27 := by apply leaf; decide +kernel
private theorem p16 : Claim 4 0 3 7 := by apply leaf; decide +kernel
theorem depth40 : task 4 0 :=
  (branch 0 0 (branch 1 0 (branch 2 0 (branch 3 0 p0 p1) p2) (branch 2 1 (branch 3 2 (branch 4 4 p3 p4) p5) p6)) (branch 1 1 (branch 2 2 (branch 3 4 (branch 4 8 p7 (branch 5 17 (branch 6 34 p8 p9) p10)) p11) p12) (branch 2 3 (branch 3 6 p13 (branch 4 13 p14 p15)) p16)))

end Broadcast.Board.EdgeCost
