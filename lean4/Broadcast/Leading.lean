import Broadcast.ScoreLimits
/-! The normalized limits used in the fixed-difference argument. -/
open Filter Topology
noncomputable section
namespace Broadcast.Grid.Index
open Plane

theorem ratio_threshold {u : ℝ} (hh : u≤1) :
    112-184*u+71*u^2 < 0 ↔ Test.switch < u := by
  have hs := Test.switch_eq 1 u
  have he : Test.first 1 u-Test.second 1 u=(112-184*u+71*u^2)/64 := by
    unfold Test.first Test.second;ring
  have hp : 0<71/64*(1*Test.other-u) := by linarith [Test.switch_in.2.2]
  rw [hs] at he
  exact (show 112-184*u+71*u^2 < 0 ↔ (71/64*(1*Test.other-u))*(1*Test.switch-u) < 0 by
    constructor <;> intro <;> linarith only [he,‹_ < _›]).trans (by
      rw [←mul_zero (71/64*(1*Test.other-u)),mul_lt_mul_iff_right₀ hp,one_mul,sub_neg])

theorem fixed_difference_limits (f : ℕ) :
    Tendsto (fun t : ℕ => (t:ℝ)/C t (t-f)) atTop (𝓝 (1/3)) ∧
    Tendsto (fun t : ℕ => (H₁ t (t-f):ℝ)/(C t (t-f):ℝ)^2) atTop (𝓝 (5/36)) ∧
    Tendsto (fun t : ℕ => (H₃ t (t-f):ℝ)/(C t (t-f):ℝ)^2) atTop (𝓝 (9/64)) := by
  have hf : Tendsto (fun t : ℕ => (f:ℝ)/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun t : ℕ => ((t-f:ℕ):ℝ)/t) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub hf
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop f] with t ht
    have : 0<t := by omega
    rw [Nat.cast_sub ht.le];field_simp
  have hw : Tendsto (fun t : ℕ => (t:ℝ)/C t (t-f)) atTop (𝓝 (1/3)) := by
    have hh := (tendsto_const_nhds (x:=(1:ℝ))).div
      ((tendsto_const_nhds (x:=(3:ℝ))).add hf) (by norm_num)
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop f] with t ht
    have : 0<t := by omega
    rw [show C t (t-f)=3*(t:ℤ)+f by unfold C;omega]
    push_cast
    change 1/(3+(f:ℝ)/t)=_
    field_simp
  have hr : ∀ᶠ t : ℕ in atTop, Range t (t-f) := by
    filter_upwards [eventually_ge_atTop (f+3)] with t ht
    constructor <;> omega
  obtain ⟨h₁,_,h₃⟩ := score_limits (T:=id) (R:=fun t => t-f) tendsto_id hr hu
  have h (A : ℕ → ℕ → ℤ) (a : ℝ)
      (hx : Tendsto (fun t : ℕ => (A t (t-f):ℝ)/(t:ℝ)^2) atTop (𝓝 a)) :
      Tendsto (fun t : ℕ => (A t (t-f):ℝ)/(C t (t-f):ℝ)^2) atTop (𝓝 (a*(1/3)^2)) := by
    apply (hx.mul (hw.pow 2)).congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [div_pow,div_mul_div_comm]
    have hz : ((t:ℝ)^2)≠0 := by positivity
    field_simp
  refine ⟨hw,?_,?_⟩
  · convert h H₁ _ h₁ using 2
    norm_num [Test.first]
  · convert h H₃ _ h₃ using 2
    norm_num [Test.second]

end Broadcast.Grid.Index
end
