import Broadcast.EdgeState
/-! Split a computational proof at any binary prefix, with the
remaining tasks discharged by kernel evaluation. -/
namespace Broadcast.Board.EdgeCost
open Branch

def next (a b : ℤ) (d : ℕ) := (activeKeys a b)[d]?.getD 0
def descend (a b : ℤ) : ℕ → ℕ → State
  | 0,_ => startAt a b
  | d+1,m => (descend a b d (m/2)).step (next a b d) (m%2 == 1)

def Claim (a b : ℤ) (d m : ℕ) := Proved (cap a b) (descend a b d m)

theorem branch {a b : ℤ} (d m : ℕ) (hl : Claim a b (d+1) (2*m))
    (hr : Claim a b (d+1) (2*m+1)) : Claim a b d m := by
  apply join (next a b d)
  · simpa only [Claim,descend,show 2*m/2=m by omega,
      show (2*m%2 == 1)=false by simp] using hl
  · simpa only [Claim,descend,show (2*m+1)/2=m by omega,
      show ((2*m+1)%2 == 1)=true by simp] using hr

theorem leaf {a b : ℤ} {d m : ℕ}
    (h : verify (cap a b) ((activeKeys a b).drop d) (descend a b d m)=true) : Claim a b d m :=
  verified h

end Broadcast.Board.EdgeCost
