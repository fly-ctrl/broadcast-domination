import Broadcast.Ambient
/-! Scaling in §4 at the level of arbitrary locally finite sets and
of the infimum. No finite-value or density-limit hypothesis. -/
open Filter
open scoped ENNReal
noncomputable section
namespace Broadcast.Plane
variable {α t r n : ℝ} {T : Set Pt}

def dilate (α : ℝ) (T : Set Pt) := (α • ·) '' T

theorem dilate_count (h : 0<α) (T : Set Pt) (n : ℝ) :
    dilate α T ∩ square (α*n) = dilate α (T ∩ square n) := by
  have hs (p : Pt) : α • p∈square (α*n) ↔ p∈square n := by
    simp only [square_mem,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← mul_neg,
      mul_le_mul_iff_right₀ h,mul_lt_mul_iff_right₀ h]
  ext p
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,hp⟩
    exact ⟨q,⟨hq,(hs q).mp hp⟩,rfl⟩
  · rintro ⟨q,⟨hq,hp⟩,rfl⟩
    exact ⟨⟨_,hq,rfl⟩,(hs q).mpr hp⟩

theorem Local.dilate (hl : Local T) (h : 0<α) : Local (dilate α T) := by
  intro n hn
  rw [←mul_div_cancel₀ n h.ne',dilate_count h]
  exact (hl (n/α) (by positivity)).image _

theorem power_dilate (h : 0<α) (t : ℝ) (p q : Pt) :
    power (α*t) (α • p) (α • q) = α*power t p q := by
  simp only [power,dist,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,←mul_sub,abs_mul,
    abs_of_pos h,← mul_add,mul_max_of_nonneg _ _ h.le,mul_zero]

theorem Covers.dilate (hc : Covers t r T) (h : 0<α) : Covers (α*t) (α*r) (dilate α T) := by
  classical
  intro p
  obtain ⟨s,hs,hr⟩ := hc (α⁻¹ • p)
  refine ⟨s.image (α • ·),?_,?_⟩
  · intro q hq
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨z,hs z hz,rfl⟩
  rw [Finset.sum_image (smul_right_injective Pt h.ne').injOn]
  refine (mul_le_mul_of_nonneg_left hr h.le).trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [← power_dilate h,smul_inv_smul₀ h.ne']

theorem dilate_density (h : 0<α) (T : Set Pt) :
    density (dilate α T) = density T / ENNReal.ofReal (α^2) := by
  have hc (n : ℝ) : ratio (dilate α T) (α*n) = (α^2)⁻¹ * ratio T n := by
    unfold ratio count
    rw [dilate_count h]
    simp only [dilate,Set.ncard_image_of_injective _
      (smul_right_injective Pt h.ne'),mul_pow,div_eq_mul_inv,mul_inv]
    ring
  let u (n : ℝ) := ENNReal.ofReal (ratio (dilate α T) n)
  have he : u ∘ OrderIso.mulLeft₀ α h = fun n => ENNReal.ofReal (α^2)⁻¹ *
      ENNReal.ofReal (ratio T n) := by
    funext n
    change ENNReal.ofReal (ratio (dilate α T) (α*n))=_
    rw [hc,ENNReal.ofReal_mul (by positivity)]
  have hw := limsup_comp u (OrderIso.mulLeft₀ α h) atTop
  rw [OrderIso.map_atTop,he,ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top,
    ENNReal.ofReal_inv_of_pos (by positivity),mul_comm] at hw
  exact hw.symm

theorem scale_delta (h : 0 < α) (t r : ℝ) :
    delta (α*t) (α*r) = delta t r / ENNReal.ofReal (α^2) := by
  have hz : ENNReal.ofReal (α^2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hu := ENNReal.ofReal_ne_top (r:=α^2)
  apply le_antisymm
  · rw [ENNReal.le_div_iff_mul_le (.inl hz) (.inl hu)]
    apply le_delta
    intro S hl hc
    rw [← ENNReal.le_div_iff_mul_le (.inl hz) (.inl hu),← dilate_density h]
    exact delta_le (hl.dilate h) (hc.dilate h)
  · apply le_delta
    intro S hl hc
    rw [ENNReal.div_le_iff hz hu]
    have hb := delta_le (hl.dilate (inv_pos.mpr h)) (hc.dilate (inv_pos.mpr h))
    rw [inv_mul_cancel_left₀ h.ne',inv_mul_cancel_left₀ h.ne',dilate_density (inv_pos.mpr h),
      inv_pow,ENNReal.ofReal_inv_of_pos (by positivity),div_eq_mul_inv,inv_inv] at hb
    exact hb

end Broadcast.Plane
end
