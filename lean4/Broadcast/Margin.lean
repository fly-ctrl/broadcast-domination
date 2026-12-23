import Broadcast.Grid
/-! Passing a one-sided inequality between two counts to upper densities.
No density limit or assumption of periodicity is needed. -/
open Finset Filter Topology
namespace Broadcast.Grid

theorem relative_count {T U : Set Pt} {b c : ℝ} (hc : 0 ≤ c) (k : ℕ)
    (h : ∀ n : ℕ, 0 < n → ((sites T n).card : ℝ) + b * (box n).card ≤
       c * (sites U (n+k)).card) :
    density T + b ≤ c * density U := by
  have almost (d : ℝ) (hd : density U < d) : density T + b ≤ c*d := by
    have he : Tendsto (fun n : ℕ => (k:ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun n : ℕ => c*d*(1 + (k:ℝ)/n)^2-b) atTop (𝓝 (c*d-b)) := by
      simpa using ((((tendsto_const_nhds (x := (1:ℝ))).add he).pow 2).const_mul (c*d)).sub_const b
    have hb : IsBoundedUnder (· ≥ ·) atTop (ratio T) :=
      ⟨0,eventually_map.mpr (Eventually.of_forall (ratio_nonneg T))⟩
    rw [← le_sub_iff_add_le]
    refine (limsup_le_limsup (u := ratio T) ?_ hb.isCoboundedUnder_le
      ht.isBoundedUnder_le).trans_eq ht.limsup_eq
    filter_upwards [eventually_gt_atTop 0,(tendsto_add_atTop_nat k).eventually
      (eventually_lt_of_limsup_lt hd (ratio_bound U))] with n hn hu
    have hu' : ratio U (n+k) < d := hu
    change ratio T n ≤ c*d*(1 + (k:ℝ)/n)^2-b
    rw [ratio,div_lt_iff₀ (by positivity)] at hu'
    rw [ratio,div_le_iff₀ (by positivity)]
    have hn' : (n:ℝ) ≠ 0 := by positivity
    have ha := h n hn
    rw [box_card] at ha
    push_cast at ha hu'
    have hg := ha.trans (mul_le_mul_of_nonneg_left hu'.le hc)
    rw [sub_mul,le_sub_iff_add_le]
    apply hg.trans_eq
    field_simp
  by_contra! hn
  let d := density U + (density T + b - c*density U)/(c+1)
  have hd : density U < d := lt_add_of_pos_right _ (div_pos (by linarith) (by linarith))
  have hs := almost d hd
  have hd' : (d-density U)*(c+1) = density T+b-c*density U := by
    unfold d
    rw [add_sub_cancel_left,div_mul_cancel₀ _ (by linarith)]
  nlinarith

end Broadcast.Grid
