import Broadcast.Excess
import Broadcast.GridGap

/-! Main result B, the two infinite families t ≥ 5. -/
noncomputable section
namespace Broadcast.Shell.Spec
open Grid

theorem lower (a : Spec) {x : ℝ} (hx : 0 < x)
    (he : (mass a.t a.r:ℝ) = a.r*x + 4) : 1/x ≤ delta a.t a.r := by
  apply le_delta (feasible a.parameters.1)
  intro T hc
  apply from_periodic hc
  intro n hn S hs hc'
  have hb := (a.balance hn hs hc').1
  have h : ((box n).card:ℝ)*a.r + (sites S n).card*4 ≤
      (sites S n).card*((mass a.t a.r):ℝ) := by exact_mod_cast hb
  rw [he] at h
  have hr : (0:ℝ) < a.r := by exact_mod_cast (show 0 < a.r by have := a.demands; omega)
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hx]
  apply le_of_mul_le_mul_right _ hr
  linarith only [h]

end Broadcast.Shell.Spec

namespace Broadcast.Grid
open Shell

def three (t : ℕ) (h : 5 ≤ t) : Spec := ⟨t-2, 3, Or.inl ⟨rfl,by omega⟩⟩
def four (t : ℕ) (h : 5 ≤ t) : Spec := ⟨t-3, 4, Or.inr ⟨rfl,by omega⟩⟩

@[simp] theorem t_three (t : ℕ) (h : 5 ≤ t) : (three t h).t = t := by
  unfold Spec.t three; dsimp; omega
@[simp] theorem t_four (t : ℕ) (h : 5 ≤ t) : (four t h).t = t := by
  unfold Spec.t four; dsimp; omega

theorem mass_three {t : ℕ} (h : 5 ≤ t) :
    (mass t 3:ℝ) = 3*(2*(t:ℝ)^2-6*t+5)+4 := by
  rw [mass_formula (by omega)]
  norm_num
  ring

theorem mass_four {t : ℕ} (h : 5 ≤ t) :
    (mass t 4:ℝ) = 4*(2*((t:ℝ)-2)^2+2)+4 := by
  rw [mass_formula (by omega)]
  norm_num
  ring

theorem exact_three_long {t : ℕ} (h : 5 ≤ t) :
    delta t 3 = 1/(2*(t:ℝ)^2-6*t+5) := by
  refine le_antisymm (upper_three (by omega)) ?_
  have hh := (three t h).lower (x := 2*(t:ℝ)^2-6*t+5)
    (by nlinarith [sq_nonneg (2*(t:ℝ)-3)]) (by
      rw [t_three,show (three t h).r = 3 by rfl]
      push_cast
      exact mass_three h)
  rwa [t_three] at hh

theorem exact_four_long {t : ℕ} (h : 5 ≤ t) :
    delta t 4 = 1/(2*((t:ℝ)-2)^2+2) := by
  refine le_antisymm (upper_four (by omega)) ?_
  have hh := (four t h).lower (x := 2*((t:ℝ)-2)^2+2)
    (by positivity) (by
      rw [t_four,show (four t h).r = 4 by rfl]
      push_cast
      exact mass_four h)
  rwa [t_four] at hh

end Broadcast.Grid
end
