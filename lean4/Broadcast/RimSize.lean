import Broadcast.Rim
/-! Count the actual occupied sites, with no duplicated edge charges. -/
open Finset
namespace Broadcast.Board.Rim

def size (m n : ℕ) (h : Bool) (s : ℤ) :=
  ∑ x ∈ range m, ∑ y ∈ range n, (tile m n h s x y).toNat

def OK (m n : ℕ) (h : Bool) (s : ℤ) := 17*size m n h s+34 ≤ 3*m*n+6*m+6*n

def choice (i j : ℕ) : Bool × ℤ := (plan[i]?.getD [])[j]?.getD (false,0)

def test (i j : ℕ) :=
  let a := choice i j
  decide (17*size (16+i) (16+j) a.1 a.2 + 34 ≤
      3*(16+i)*(16+j)+6*(16+i)+6*(16+j))

end Broadcast.Board.Rim
