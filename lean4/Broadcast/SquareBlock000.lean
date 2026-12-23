import Broadcast.QuarterPath

namespace Broadcast.Quarter
set_option maxHeartbeats 20000000
set_option maxRecDepth 14000
set_option Elab.async false

private theorem n7 : Claim 4 0 := finish 4 0 (by decide +kernel)
private theorem n8 : Claim 6 4 := finish 6 4 (by decide +kernel)
private theorem n9 : Claim 7 10 := finish 7 10 (by decide +kernel)
private theorem n10 : Claim 7 11 := finish 7 11 (by decide +kernel)
private theorem n11 : Claim 6 5 := merge 6 5 (by decide +kernel) n9 n10
private theorem n12 : Claim 5 2 := merge 5 2 (by decide +kernel) n8 n11
private theorem n13 : Claim 7 12 := finish 7 12 (by decide +kernel)
private theorem n14 : Claim 8 26 := finish 8 26 (by decide +kernel)
private theorem n15 : Claim 9 54 := finish 9 54 (by decide +kernel)
private theorem n16 : Claim 9 55 := finish 9 55 (by decide +kernel)
private theorem n17 : Claim 8 27 := merge 8 27 (by decide +kernel) n15 n16
private theorem n18 : Claim 7 13 := merge 7 13 (by decide +kernel) n14 n17
private theorem n19 : Claim 6 6 := merge 6 6 (by decide +kernel) n13 n18
private theorem n20 : Claim 8 28 := finish 8 28 (by decide +kernel)
private theorem n21 : Claim 10 116 := finish 10 116 (by decide +kernel)
private theorem n22 : Claim 11 234 := finish 11 234 (by decide +kernel)
private theorem n23 : Claim 12 470 := finish 12 470 (by decide +kernel)
private theorem n24 : Claim 13 942 := finish 13 942 (by decide +kernel)
private theorem n25 : Claim 13 943 := finish 13 943 (by decide +kernel)
private theorem n26 : Claim 12 471 := merge 12 471 (by decide +kernel) n24 n25
private theorem n27 : Claim 11 235 := merge 11 235 (by decide +kernel) n23 n26
private theorem n28 : Claim 10 117 := merge 10 117 (by decide +kernel) n22 n27
private theorem n29 : Claim 9 58 := merge 9 58 (by decide +kernel) n21 n28
private theorem n30 : Claim 10 118 := finish 10 118 (by decide +kernel)
private theorem n31 : Claim 10 119 := finish 10 119 (by decide +kernel)
private theorem n32 : Claim 9 59 := merge 9 59 (by decide +kernel) n30 n31
private theorem n33 : Claim 8 29 := merge 8 29 (by decide +kernel) n29 n32
private theorem n34 : Claim 7 14 := merge 7 14 (by decide +kernel) n20 n33
private theorem n35 : Claim 8 30 := finish 8 30 (by decide +kernel)
private theorem n36 : Claim 9 62 := finish 9 62 (by decide +kernel)
private theorem n37 : Claim 9 63 := finish 9 63 (by decide +kernel)
private theorem n38 : Claim 8 31 := merge 8 31 (by decide +kernel) n36 n37
private theorem n39 : Claim 7 15 := merge 7 15 (by decide +kernel) n35 n38
private theorem n40 : Claim 6 7 := merge 6 7 (by decide +kernel) n34 n39
private theorem n41 : Claim 5 3 := merge 5 3 (by decide +kernel) n19 n40
private theorem n42 : Claim 4 1 := merge 4 1 (by decide +kernel) n12 n41
theorem block0 : Claim 3 0 := merge 3 0 (by decide +kernel) n7 n42

end Broadcast.Quarter
