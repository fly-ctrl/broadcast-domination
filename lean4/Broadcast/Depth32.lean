import Broadcast.EdgePath

namespace Broadcast.Board.EdgeCost
set_option maxHeartbeats 9000000
set_option maxRecDepth 7000
set_option Elab.async false

private theorem p0 : Claim 3 2 16 0 := by apply leaf; decide +kernel
private theorem p1 : Claim 3 2 16 1 := by apply leaf; decide +kernel
private theorem p2 : Claim 3 2 16 2 := by apply leaf; decide +kernel
private theorem p3 : Claim 3 2 18 12 := by apply leaf; decide +kernel
private theorem p4 : Claim 3 2 18 13 := by apply leaf; decide +kernel
private theorem p5 : Claim 3 2 17 7 := by apply leaf; decide +kernel
private theorem p6 : Claim 3 2 16 4 := by apply leaf; decide +kernel
private theorem p7 : Claim 3 2 16 5 := by apply leaf; decide +kernel
private theorem p8 : Claim 3 2 15 3 := by apply leaf; decide +kernel
private theorem p9 : Claim 3 2 15 4 := by apply leaf; decide +kernel
private theorem p10 : Claim 3 2 15 5 := by apply leaf; decide +kernel
private theorem p11 : Claim 3 2 14 3 := by apply leaf; decide +kernel
private theorem p12 : Claim 3 2 12 1 := by apply leaf; decide +kernel
private theorem p13 : Claim 3 2 11 1 := by apply leaf; decide +kernel
private theorem p14 : Claim 3 2 10 1 := by apply leaf; decide +kernel
private theorem p15 : Claim 3 2 9 1 := by apply leaf; decide +kernel
private theorem p16 : Claim 3 2 9 2 := by apply leaf; decide +kernel
private theorem p17 : Claim 3 2 9 3 := by apply leaf; decide +kernel
private theorem p18 : Claim 3 2 9 4 := by apply leaf; decide +kernel
private theorem p19 : Claim 3 2 9 5 := by apply leaf; decide +kernel
private theorem p20 : Claim 3 2 8 3 := by apply leaf; decide +kernel
private theorem p21 : Claim 3 2 13 128 := by apply leaf; decide +kernel
private theorem p22 : Claim 3 2 13 129 := by apply leaf; decide +kernel
private theorem p23 : Claim 3 2 12 65 := by apply leaf; decide +kernel
private theorem p24 : Claim 3 2 11 33 := by apply leaf; decide +kernel
private theorem p25 : Claim 3 2 10 17 := by apply leaf; decide +kernel
private theorem p26 : Claim 3 2 9 9 := by apply leaf; decide +kernel
private theorem p27 : Claim 3 2 8 5 := by apply leaf; decide +kernel
private theorem p28 : Claim 3 2 7 3 := by apply leaf; decide +kernel
private theorem p29 : Claim 3 2 10 32 := by apply leaf; decide +kernel
private theorem p30 : Claim 3 2 10 33 := by apply leaf; decide +kernel
private theorem p31 : Claim 3 2 9 17 := by apply leaf; decide +kernel
private theorem p32 : Claim 3 2 8 9 := by apply leaf; decide +kernel
private theorem p33 : Claim 3 2 7 5 := by apply leaf; decide +kernel
private theorem p34 : Claim 3 2 6 3 := by apply leaf; decide +kernel
private theorem p35 : Claim 3 2 4 1 := by apply leaf; decide +kernel
private theorem p36 : Claim 3 2 3 1 := by apply leaf; decide +kernel
private theorem p37 : Claim 3 2 2 1 := by apply leaf; decide +kernel
private theorem p38 : Claim 3 2 1 1 := by apply leaf; decide +kernel
theorem depth32 : task 3 2 :=
  (branch 0 0 (branch 1 0 (branch 2 0 (branch 3 0 (branch 4 0 (branch 5 0 (branch 6 0 (branch 7 0 (branch 8 0 (branch 9 0 (branch 10 0 (branch 11 0 (branch 12 0 (branch 13 0 (branch 14 0 (branch 15 0 p0 p1) (branch 15 1 p2 (branch 16 3 (branch 17 6 p3 p4) p5))) (branch 14 1 (branch 15 2 p6 p7) p8)) (branch 13 1 (branch 14 2 p9 p10) p11)) p12) p13) p14) p15) (branch 8 1 p16 p17)) (branch 7 1 (branch 8 2 p18 p19) p20)) (branch 6 1 (branch 7 2 (branch 8 4 (branch 9 8 (branch 10 16 (branch 11 32 (branch 12 64 p21 p22) p23) p24) p25) p26) p27) p28)) (branch 5 1 (branch 6 2 (branch 7 4 (branch 8 8 (branch 9 16 p29 p30) p31) p32) p33) p34)) p35) p36) p37) p38)

end Broadcast.Board.EdgeCost
