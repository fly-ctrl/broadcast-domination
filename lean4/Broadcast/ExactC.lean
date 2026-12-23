import Broadcast.RectLower
import Broadcast.QuarterJoin
import Broadcast.QuarterChecked
/-! Theorem C. The 16-square lower bound is a separate argument.
It does not use the rectangle transfer table. -/
namespace Broadcast.Board

theorem square_minimum : gamma 3 3 16 16=53 := by
  obtain ⟨S,hS,hE⟩ := realized 16 16
  exact le_antisymm square16.1 ((Quarter.required16 hS Quarter.checked16).trans_eq hE)

theorem exact_C :
    (∀ m n, 8 ≤ m → 8 ≤ n → (30*m*n+27*m+27*n+24+169)/170 ≤ gamma 3 3 m n) ∧
    (∀ m n, 16 ≤ m → 16 ≤ n → gamma 3 3 m n ≤ (3*m*n+6*m+6*n)/17-2 ∧
      gamma 3 3 m n < old m n) ∧
    gamma 3 3 16 16=53 ∧ old 16 16=60 :=
  ⟨fun _ _ => lower_C,fun _ _ hm hn => ⟨upper_C hm hn,all_counterexamples hm hn⟩,
    square_minimum,square16.2.2⟩

end Broadcast.Board
