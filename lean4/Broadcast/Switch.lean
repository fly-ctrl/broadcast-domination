import Broadcast.Rigid
import Broadcast.Boxes
import Broadcast.Tiling
/-! The switch of the two determinant optima. -/
noncomputable section
namespace Broadcast.Plane.Test
variable {t r : ℝ}

theorem first_pos (hr : 0 < r) (t : ℝ) : 0 < first t r := by unfold first; positivity
theorem second_pos (hr : 0 < r) (ht : r ≤ t) : 0 < second t r := by
  have hh : 0 < 4*t-r := by linarith
  unfold second; positivity

theorem goal_pos (hr : 0 < r) (t : ℝ) : 0 < goal t r := (first_pos hr t).trans_le (le_max_left ..)

theorem first_patch (hr : 0 < r) (ht : r ≤ t) : ∀ x, Served t r (shape₁ t r) x :=
  Gap.served (a:=r/2) (b:=r/2) (D:=2*t-r) ⟨rfl,hr,ht,by linarith,by linarith,by linarith⟩

theorem second_range (hr : 0 < r) (he : first t r ≤ second t r) :
    13*(4*t-r)/40 ≤ t := by
  unfold first second at he
  by_contra! h
  have h₁ := mul_nonneg (show 0 ≤ 13*(4*t-r)/40-t by linarith)
    (show 0 ≤ 6*(4*t-r)-8*(t+13*(4*t-r)/40) by linarith)
  linarith only [he,h₁,sq_pos_of_pos (show 0 < 4*t-r by linarith)]

theorem second_patch (hr : 0 < r) (ht : r ≤ t) (he : first t r ≤ second t r) :
    ∀ x, Served t r (shape₂ t r) x := by
  let C := 4*t-r
  have hc : 0 < C := by dsimp [C]; linarith
  have hu := box_G hc (p:=5*C/16) (h:=0) (by linarith) (by linarith)
    le_rfl (by linarith) (second_range hr he) (by unfold C; linarith)
  rw [show 4*t-C=r by unfold C; ring,show 2*(5*C/16)-C/2-0=2*C/16 by ring,
    show C/2-5*C/16-0=3*C/16 by ring,show C-2*(5*C/16)=6*C/16 by ring] at hu
  exact hu

def switch := (92-16*Real.sqrt 2)/71
def other := (92+16*Real.sqrt 2)/71

theorem switch_in : 0 < switch ∧ switch < 1 ∧ 1 < other := by
  have h₁ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h₂ := Real.sqrt_pos_of_pos (by norm_num : (0:ℝ)<2)
  unfold switch other
  refine ⟨?_,?_,by linarith⟩ <;> nlinarith

theorem switch_eq (t r : ℝ) :
    first t r - second t r = 71/64*(t*other-r)*(t*switch-r) := by
  unfold first second switch other
  linear_combination (4/71*t^2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem switch_iff (hr : 0 < r) (ht : r ≤ t) :
    (second t r ≤ first t r ↔ r/t ≤ switch) ∧
    (first t r ≤ second t r ↔ switch ≤ r/t) ∧
    (first t r = second t r ↔ r/t = switch) := by
  have hp := hr.trans_le ht
  have hq := mul_lt_mul_of_pos_left switch_in.2.2 hp
  have hf : 0 < 71/64*(t*other-r) := by
    have : 0 < t*other-r := by linarith
    positivity
  have h₁ : second t r ≤ first t r ↔ r/t ≤ switch := by
    rw [← sub_nonneg,switch_eq,mul_nonneg_iff_of_pos_left hf,sub_nonneg,div_le_iff₀ hp,mul_comm t]
  have h₂ : first t r ≤ second t r ↔ switch ≤ r/t := by
    rw [← sub_nonpos,switch_eq,← not_lt,mul_pos_iff_of_pos_left hf,not_lt,sub_nonpos,le_div_iff₀ hp,mul_comm t]
  exact ⟨h₁,h₂,by rw [le_antisymm_iff,h₁,h₂,le_antisymm_iff,and_comm]⟩

end Broadcast.Plane.Test
end
