import Broadcast.OriginalComparisons
import Broadcast.ResultC
/-! The square and all rectangles, with towers as sets of integer
points and real sums over those sets, as in Section 15. -/
namespace Broadcast.Text

theorem C :
    (∀ m n : ℕ, 8≤m → 8≤n → ∃ k, IsLeast (boardCosts m n) k ∧
      ⌈(30*(m:ℝ)*n+27*m+27*n+24)/170⌉ ≤ (k:ℤ) ∧
      (16≤m → 16≤n →
        (k:ℤ) ≤ ⌊(3*(m:ℝ)*n+6*m+6*n)/17⌋-2 ∧ (k:ℤ) < ⌊((m:ℝ)+2)*(n+2)/5⌋-4)) ∧
    IsLeast (boardCosts 16 16) 53 ∧ ⌊((16:ℝ)+2)*(16+2)/5⌋-4=(60:ℤ) := by
  refine ⟨fun _ _ => rectangles,?_,?_⟩
  · simpa only [Board.square_minimum] using board_least 16 16
  · have h := old_floor (m:=16) (n:=16) (by decide) (by decide)
    rw [Paper.C.2.2.2] at h
    push_cast at h
    exact h.symm

end Broadcast.Text
