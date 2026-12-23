import Broadcast.Tests
/-! The determinant and probe exclusions, in original scale. -/
noncomputable section
namespace Broadcast.Plane.Test.Case
variable {t r p q z w : ℝ} (h : Case t r p q z w)
include h

theorem exclude_one : 4*t-r < 2*p+w+z := by
  by_contra! hh
  have hv := h.h₂
  unfold second area at hv
  have hx := mul_le_mul_of_nonneg_left hh h.hp.le
  have hy := mul_le_mul_of_nonneg_right h.le h.hz
  nlinarith only [hv,hx,hy,sq_nonneg (4*p-(4*t-r)),sq_pos_of_pos (show 0 < 4*t-r by
    linarith [h.tpos,h.ht])]

theorem exclude_two (hh : 2*p+w ≤ 4*t-r) (hu : q+w/2 < t) : 2*(t-p) ≤ z := by
  by_contra! hz
  have hq : q*z < (t-w/2)*(2*(t-p)) :=
    mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by linarith) hz h.hz (by linarith [h.hq])
  have hd := h.h₁
  unfold first area at hd
  have hp : 0 ≤ 2*p-t := by linarith [h.third,h.tpos]
  have h₀ := mul_le_mul_of_nonneg_left hh hp
  nlinarith only [h₀,hq,hd,sq_nonneg (4*p-(4*t-r)),
    mul_nonneg (sub_nonneg.mpr h.ht) (show 0 ≤ 4*t-2*r by linarith [h.ht,h.tpos])]

theorem high_w (ha : p+z < t) : 9*(4*t-r)^2/64 < t*w := by
  have hu := h.h₂
  unfold second area at hu
  have hb := mul_lt_mul_of_pos_left ha h.hp
  have he := mul_le_mul_of_nonneg_right h.le h.hz
  have hv := mul_nonneg (show 0 ≤ w-p by linarith [h.hw]) (show 0 ≤ t-p by linarith [h.hz])
  nlinarith only [hb,he,hu,hv]

theorem very_high (ha : p+z < t) : 81*t/64 < w := by
  have he := h.high_w ha
  apply lt_of_mul_lt_mul_left _ h.tpos.le
  nlinarith only [he,mul_nonneg (sub_nonneg.mpr h.ht)
    (show 0 ≤ 7*t-r by linarith [h.ht,h.tpos])]

theorem exclude_three (ha : p+z < t) (hu : 3*w/2-q < t) :
    6*t-r < 4*p+w+z := by
  let C := 4*t-r
  have hl : 3*t ≤ C := by unfold C; linarith [h.ht]
  have hc : 0 < C := by linarith [h.tpos]
  have hp : 115*C/384 < p := by
    apply lt_of_mul_lt_mul_left _ h.tpos.le
    have he : 9*C^2/64 < t*w := h.high_w ha
    have hf := mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 81*C+128*t by linarith [h.tpos])
    nlinarith only [he,hf,mul_lt_mul_of_pos_left (show 3*w/2-t < p by linarith [h.le]) h.tpos]
  by_contra! hh
  have he : 4*p+w+z ≤ 5*C/3 := by unfold C; linarith [h.ht]
  have hv : 9*C^2/64 ≤ p*w+q*z := h.h₂
  have hn := mul_nonneg (sub_nonneg.mpr hp.le)
    (show 0 ≤ 4*(p+115*C/384)-5*C/3 by linarith)
  nlinarith only [hn,hv,mul_le_mul_of_nonneg_right h.le h.hz,
    mul_le_mul_of_nonneg_left he h.hp.le,sq_pos_of_pos hc]

end Broadcast.Plane.Test.Case
end
