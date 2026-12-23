import Broadcast.EdgePath

namespace Broadcast.Board.EdgeCost
set_option maxHeartbeats 9000000
set_option maxRecDepth 7000
set_option Elab.async false

private theorem p0 : Claim 4 2 16 0 := by apply leaf; decide +kernel
private theorem p1 : Claim 4 2 17 2 := by apply leaf; decide +kernel
private theorem p2 : Claim 4 2 17 3 := by apply leaf; decide +kernel
private theorem p3 : Claim 4 2 16 2 := by apply leaf; decide +kernel
private theorem p4 : Claim 4 2 20 48 := by apply leaf; decide +kernel
private theorem p5 : Claim 4 2 20 49 := by apply leaf; decide +kernel
private theorem p6 : Claim 4 2 19 25 := by apply leaf; decide +kernel
private theorem p7 : Claim 4 2 18 13 := by apply leaf; decide +kernel
private theorem p8 : Claim 4 2 17 7 := by apply leaf; decide +kernel
private theorem p9 : Claim 4 2 17 8 := by apply leaf; decide +kernel
private theorem p10 : Claim 4 2 18 18 := by apply leaf; decide +kernel
private theorem p11 : Claim 4 2 18 19 := by apply leaf; decide +kernel
private theorem p12 : Claim 4 2 16 5 := by apply leaf; decide +kernel
private theorem p13 : Claim 4 2 15 3 := by apply leaf; decide +kernel
private theorem p14 : Claim 4 2 16 8 := by apply leaf; decide +kernel
private theorem p15 : Claim 4 2 17 18 := by apply leaf; decide +kernel
private theorem p16 : Claim 4 2 17 19 := by apply leaf; decide +kernel
private theorem p17 : Claim 4 2 15 5 := by apply leaf; decide +kernel
private theorem p18 : Claim 4 2 15 6 := by apply leaf; decide +kernel
private theorem p19 : Claim 4 2 15 7 := by apply leaf; decide +kernel
private theorem p20 : Claim 4 2 12 1 := by apply leaf; decide +kernel
private theorem p21 : Claim 4 2 11 1 := by apply leaf; decide +kernel
private theorem p22 : Claim 4 2 10 1 := by apply leaf; decide +kernel
private theorem p23 : Claim 4 2 11 4 := by apply leaf; decide +kernel
private theorem p24 : Claim 4 2 11 5 := by apply leaf; decide +kernel
private theorem p25 : Claim 4 2 10 3 := by apply leaf; decide +kernel
private theorem p26 : Claim 4 2 10 4 := by apply leaf; decide +kernel
private theorem p27 : Claim 4 2 10 5 := by apply leaf; decide +kernel
private theorem p28 : Claim 4 2 9 3 := by apply leaf; decide +kernel
private theorem p29 : Claim 4 2 13 64 := by apply leaf; decide +kernel
private theorem p30 : Claim 4 2 13 65 := by apply leaf; decide +kernel
private theorem p31 : Claim 4 2 12 33 := by apply leaf; decide +kernel
private theorem p32 : Claim 4 2 11 17 := by apply leaf; decide +kernel
private theorem p33 : Claim 4 2 10 9 := by apply leaf; decide +kernel
private theorem p34 : Claim 4 2 9 5 := by apply leaf; decide +kernel
private theorem p35 : Claim 4 2 8 3 := by apply leaf; decide +kernel
private theorem p36 : Claim 4 2 15 512 := by apply leaf; decide +kernel
private theorem p37 : Claim 4 2 15 513 := by apply leaf; decide +kernel
private theorem p38 : Claim 4 2 14 257 := by apply leaf; decide +kernel
private theorem p39 : Claim 4 2 13 129 := by apply leaf; decide +kernel
private theorem p40 : Claim 4 2 12 65 := by apply leaf; decide +kernel
private theorem p41 : Claim 4 2 11 33 := by apply leaf; decide +kernel
private theorem p42 : Claim 4 2 10 17 := by apply leaf; decide +kernel
private theorem p43 : Claim 4 2 9 9 := by apply leaf; decide +kernel
private theorem p44 : Claim 4 2 8 5 := by apply leaf; decide +kernel
private theorem p45 : Claim 4 2 7 3 := by apply leaf; decide +kernel
private theorem p46 : Claim 4 2 13 256 := by apply leaf; decide +kernel
private theorem p47 : Claim 4 2 13 257 := by apply leaf; decide +kernel
private theorem p48 : Claim 4 2 12 129 := by apply leaf; decide +kernel
private theorem p49 : Claim 4 2 11 65 := by apply leaf; decide +kernel
private theorem p50 : Claim 4 2 10 33 := by apply leaf; decide +kernel
private theorem p51 : Claim 4 2 9 17 := by apply leaf; decide +kernel
private theorem p52 : Claim 4 2 8 9 := by apply leaf; decide +kernel
private theorem p53 : Claim 4 2 7 5 := by apply leaf; decide +kernel
private theorem p54 : Claim 4 2 6 3 := by apply leaf; decide +kernel
private theorem p55 : Claim 4 2 4 1 := by apply leaf; decide +kernel
private theorem p56 : Claim 4 2 3 1 := by apply leaf; decide +kernel
private theorem p57 : Claim 4 2 5 8 := by apply leaf; decide +kernel
private theorem p58 : Claim 4 2 5 9 := by apply leaf; decide +kernel
private theorem p59 : Claim 4 2 4 5 := by apply leaf; decide +kernel
private theorem p60 : Claim 4 2 3 3 := by apply leaf; decide +kernel
private theorem p61 : Claim 4 2 5 16 := by apply leaf; decide +kernel
private theorem p62 : Claim 4 2 5 17 := by apply leaf; decide +kernel
private theorem p63 : Claim 4 2 4 9 := by apply leaf; decide +kernel
private theorem p64 : Claim 4 2 3 5 := by apply leaf; decide +kernel
private theorem p65 : Claim 4 2 2 3 := by apply leaf; decide +kernel
theorem depth42 : task 4 2 :=
  (branch 0 0 (branch 1 0 (branch 2 0 (branch 3 0 (branch 4 0 (branch 5 0 (branch 6 0 (branch 7 0 (branch 8 0 (branch 9 0 (branch 10 0 (branch 11 0 (branch 12 0 (branch 13 0 (branch 14 0 (branch 15 0 p0 (branch 16 1 p1 p2)) (branch 15 1 p3 (branch 16 3 (branch 17 6 (branch 18 12 (branch 19 24 p4 p5) p6) p7) p8))) (branch 14 1 (branch 15 2 (branch 16 4 p9 (branch 17 9 p10 p11)) p12) p13)) (branch 13 1 (branch 14 2 (branch 15 4 p14 (branch 16 9 p15 p16)) p17) (branch 14 3 p18 p19))) p20) p21) p22) (branch 9 1 (branch 10 2 p23 p24) p25)) (branch 8 1 (branch 9 2 p26 p27) p28)) (branch 7 1 (branch 8 2 (branch 9 4 (branch 10 8 (branch 11 16 (branch 12 32 p29 p30) p31) p32) p33) p34) p35)) (branch 6 1 (branch 7 2 (branch 8 4 (branch 9 8 (branch 10 16 (branch 11 32 (branch 12 64 (branch 13 128 (branch 14 256 p36 p37) p38) p39) p40) p41) p42) p43) p44) p45)) (branch 5 1 (branch 6 2 (branch 7 4 (branch 8 8 (branch 9 16 (branch 10 32 (branch 11 64 (branch 12 128 p46 p47) p48) p49) p50) p51) p52) p53) p54)) p55) p56) (branch 2 1 (branch 3 2 (branch 4 4 p57 p58) p59) p60)) (branch 1 1 (branch 2 2 (branch 3 4 (branch 4 8 p61 p62) p63) p64) p65))

end Broadcast.Board.EdgeCost
