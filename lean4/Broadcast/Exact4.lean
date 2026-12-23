import Broadcast.Settle4
import Broadcast.PairData
import Broadcast.GateData43
import Broadcast.GateData44
import Broadcast.Canonical43
import Broadcast.Canonical44
import Broadcast.Sites4
import Broadcast.Review4
import Broadcast.LongSmall
import Broadcast.Exact33
import Broadcast.Exact34
import Broadcast.Short

/-! Numerical part of Theorem B for all strengths. This file
does not assume periodicity of the broadcast. -/
namespace Broadcast
open Packed
set_option exponentiation.threshold 2048
set_option maxRecDepth 4000

namespace Four3

theorem valid : problem.Valid := by
  refine ⟨?_,low,?_⟩
  · unfold Scale.Valid; decide +kernel
  · decide +kernel

theorem unrestricted : problem.Universal debit bonus :=
  Problem.universal valid canonical
    (Problem.stable valid.2.2 first_motion first_three debit1 bonus1)
    (Problem.stable valid.2.2 second_motion second_three debit2 bonus2)

theorem bound : (1:ℝ)/13 ≤ Grid.delta 4 3 := by
  have he := Packed.lower valid aligned unrestricted (by decide +kernel)
  change ((240*3:ℕ):ℝ) / ((240*44-1200:ℕ):ℝ) ≤ Grid.delta 4 3 at he
  norm_num at he ⊢
  exact he

end Four3

namespace Four4

theorem valid : problem.Valid := by
  refine ⟨?_,low,?_⟩
  · unfold Scale.Valid; decide +kernel
  · decide +kernel

theorem unrestricted : problem.Universal debit bonus :=
  Problem.universal valid canonical
    (Problem.stable valid.2.2 first_motion first_four debit1 bonus1)
    (Problem.stable valid.2.2 second_motion second_four debit2 bonus2)

theorem bound : (1:ℝ)/10 ≤ Grid.delta 4 4 := by
  have he := Packed.lower valid aligned unrestricted (by decide +kernel)
  change ((240*4:ℕ):ℝ) / ((240*44-960:ℕ):ℝ) ≤ Grid.delta 4 4 at he
  norm_num at he ⊢
  exact he

end Four4

namespace Grid

theorem exact43 : delta 4 3 = 1/13 := by
  refine le_antisymm ?_ Four3.bound
  have he := upper_three (by decide : 4 ≤ 4)
  norm_num at he ⊢
  exact he

theorem exact44 : delta 4 4 = 1/10 := by
  refine le_antisymm ?_ Four4.bound
  have he := upper_four (by decide : 4 ≤ 4)
  norm_num at he ⊢
  exact he

theorem exact_three {t : ℕ} (h : 4 ≤ t) :
    delta t 3 = 1/(2*(t:ℝ)^2-6*t+5) := by
  rcases h.eq_or_lt with rfl|ht
  · rw [exact43]; norm_num
  · exact exact_three_long ht

theorem exact_four {t : ℕ} (h : 4 ≤ t) :
    delta t 4 = 1/(2*((t:ℝ)-2)^2+2) := by
  rcases h.eq_or_lt with rfl|ht
  · rw [exact44]; norm_num
  · exact exact_four_long ht

theorem numerical_B :
    (∀ T, ¬ Covers 1 3 T ∧ ¬ Covers 1 4 T) ∧
    delta 2 3 = 1/2 ∧ delta 3 3 = 3/17 ∧
    (∀ t : ℕ, 4 ≤ t → delta t 3 = 1/(2*(t:ℝ)^2-6*t+5)) ∧
    delta 2 4 = 2/3 ∧ delta 3 4 = 2/9 ∧
    (∀ t : ℕ, 4 ≤ t → delta t 4 = 1/(2*((t:ℝ)-2)^2+2)) :=
  ⟨fun T => ⟨strength_one (by decide) T,strength_one (by decide) T⟩,
    exact23,exact33,fun _ => exact_three,exact24,exact34,fun _ => exact_four⟩

end Grid
end Broadcast
