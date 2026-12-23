import Broadcast.Patches
/-! Domains for the four coverage statements. For G,I use C=960u
in ordinary variables. In H, h is λ/4. In F, (u,p,h,t) are the
four parameters (k,e,d,k mod 2) and all coordinates are doubled. -/
namespace Broadcast.Linear
open Form

def chartG : Patch :=
  ⟨P,times 2 P-times 480 U-H,P+H-times 480 U,times 960 U-times 2 P,0,0,
    T,times 4 T-times 960 U,times 240 U,
    [P-times 270 U,times 330 U-P,H,times 15 U-H,T-times 312 U,times 320 U-T]⟩

def chartI : Patch :=
  ⟨P,times 2 P-times 480 U-H,P-H-times 480 U,times 960 U-times 2 P,0,0,
    T,times 4 T-times 960 U,times 240 U+H,
    [P-times 292 U,times 308 U-P,H,times 5 U-H,T-times 312 U,times 320 U-T]⟩

def chartH (e b : ℤ) : Patch :=
  ⟨times 480 U-times 2 P,times 480 U-P,times 2 P-times (2*e) H,-P-times (2*e) H,
    times (-2*e) H,times (2*(2*b-e)) H,T,times 4 T-times 960 U,times 240 U+times e H,
    [P-times 174 U,times 186 U-P,H,times 5 U-times 2 H,T-times 312 U,times 320 U-T]⟩

def chartF : Patch :=
  let a := times 5 U-times 4 H
  let b := times 3 U+P
  let c := U-times 2 H-P
  let f := times 4 U-times 2 H
  let g := times 3 U-times 2 H-T
  let s := times 4 U+times 2 P
  ⟨a-b,a-c,times 3 b-a,times 3 c-a,times 2 f-a-b,times 2 g-a-c,s,s,a-times 2 c,
    [U-times 2 P-times 4 H+T,U-times 2 P-times 2 H-T,T,H,P,P+H-T]⟩

end Broadcast.Linear
