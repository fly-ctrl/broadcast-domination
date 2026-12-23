import Broadcast.ExactC
import Broadcast.RealBounds
/-! Section 1, Theorem C, including both the weaker size restriction
for the lower bound and actual floor/ceiling in the integer ring. -/
noncomputable section
namespace Broadcast.Paper
open Board

theorem C :
    (∀ m n : ℕ, 8≤m → 8≤n →
      ⌈(30*(m:ℝ)*n+27*m+27*n+24)/170⌉ ≤ (gamma 3 3 m n:ℤ)) ∧
    (∀ m n : ℕ, 16≤m → 16≤n →
      ⌈(30*(m:ℝ)*n+27*m+27*n+24)/170⌉ ≤ (gamma 3 3 m n:ℤ) ∧
      (gamma 3 3 m n:ℤ) ≤ ⌊(3*(m:ℝ)*n+6*m+6*n)/17⌋ - 2 ∧
      gamma 3 3 m n < old m n) ∧
    gamma 3 3 16 16=53 ∧ old 16 16=60 :=
  ⟨fun _ _ => lower_ceil,fun _ _ hm hn => ⟨(rectangles_real hm hn).1,
    upper_floor hm hn,all_counterexamples hm hn⟩,square_minimum,square16.2.2⟩

end Broadcast.Paper
end
