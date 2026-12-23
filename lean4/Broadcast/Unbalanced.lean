import Broadcast.Nonzero

/-! For any period, the axial and diagonal projections of a constant
signal configuration are constant, even before the exact period is known. -/
open Finset
noncomputable section
namespace Broadcast.Spectrum
open Grid
variable {n t : ℕ} {a b : ℂ}

theorem axial (ht : 0 < t) (ha : ‖a‖ = 1) (h : P t a = P t 1) : a = 1 := by
  have h₀ : (∑ i ∈ rim t, (edge t i:ℝ)*(1-(a^i).re)) = 0 := by
    have hu := congrArg Complex.re h
    simp [P,probe,Complex.re_sum,Complex.mul_re] at hu
    simp only [mul_sub,mul_one,sum_sub_distrib,hu,sub_self]
  have h₁ (i : ℤ) (_ : i ∈ rim t) : 0 ≤ (edge t i:ℝ)*(1-(a^i).re) := by
    refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    exact (Complex.re_le_norm _).trans (by simp [norm_zpow,ha])
  have h₂ : (1:ℤ) ∈ rim t := mem_Icc.mpr (by omega)
  have h₃ := (sum_eq_zero_iff_of_nonneg h₁).mp h₀ 1 h₂
  rw [zpow_one] at h₃
  have hr : 1 = a.re := sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left
    (by unfold edge; split <;> norm_num))
  apply sub_eq_zero.mp
  rw [← Complex.normSq_eq_zero,Complex.normSq_sub,← Complex.sq_norm,ha]
  simp [← hr]
  norm_num

theorem equal_P (t : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (he : transform t a b = 0) :
    P t a = P t b := by
  apply sub_eq_zero.mp
  rw [← difference t ha hb,he,mul_zero]

theorem no_forbidden (ht : 3 ≤ t) (hn : 0 < n) (ha : Root n a) (hb : Root n b)
    (he : Nontriv a b) (hz : transform t a b = 0) : ¬ Forbidden a b := by
  have e := equal_P t (ha.nz hn) (hb.nz hn) hz
  have hu : a ≠ 1 := by
    intro h
    rw [h] at e
    have h' := axial (by omega) (Complex.norm_eq_one_of_pow_eq_one hb hn.ne') e.symm
    exact he.elim (· h) (· h')
  rintro (h|h|h)
  · exact hu h
  · rw [h] at e
    exact hu (axial (by omega) (Complex.norm_eq_one_of_pow_eq_one ha hn.ne') e)
  · exact no_diag ht hn ha hb ((trace_eq (ha.nz hn) (hb.nz hn)).mpr h) hu hz

end Broadcast.Spectrum
namespace Broadcast.Grid
open Spectrum

theorem balanced_any {n t : ℕ} {T : Set Pt} (ht : 3 ≤ t) (hc : ConstantRaw t T)
    (hn : 0 < n) (hp : AxisPeriods n T) : BalancedLines n T := by
  apply (balanced_iff hn hp).mpr
  intro a b ha hb he hf
  by_contra h
  exact no_forbidden ht hn ha hb he (support hn hp hc ha hb he h) hf

end Broadcast.Grid
end
