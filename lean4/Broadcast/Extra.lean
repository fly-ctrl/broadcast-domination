import Broadcast.Halfway
/-! Excluding the two extra center pairs. The quadratic gap is a
strictly positive sum of squares and nonnegative terms. -/
noncomputable section
namespace Broadcast.Plane.Test
variable {t r p q z w : ℝ}

def extra (t p q z w : ℝ) := max (t-max ((3*p-z)/2) ((3*q+w)/2)) 0
theorem extra_pos : 0 < extra t p q z w ↔ 3*p-z < 2*t ∧ 3*q+w < 2*t := by
  rw [extra,lt_max_iff,or_iff_left (lt_irrefl _),sub_pos,max_lt_iff]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem gap_quad (ht : 0 < t) (hr : r ≤ t) (p : ℝ) :
    p*(4*t-r-2*p)+(3*p-(2*t-r))^2/16 < second t r := by
  have e : 64*92*(second t r-(p*(4*t-r-2*p)+(3*p-(2*t-r))^2/16)) =
      (92*p+12*(2*t-r)-32*(4*t-r))^2 +
        4*(7*t^2 + 218*t*(t-r)+15*(t-r)^2) := by unfold second; ring
  linarith only [e, sq_nonneg (92*p+12*(2*t-r)-32*(4*t-r)),sq_pos_of_pos ht,
    mul_nonneg ht.le (sub_nonneg.mpr hr),sq_nonneg (t-r)]

theorem bad_quad (ht : 0 < t) (hr : r ≤ t) (hp : 2*t < 3*p)
    (hw : 0 < w) (hq : 0 ≤ q) (hz : 0 ≤ z)
    (h₀ : 2*p+w ≤ 4*t-r) (hu : p+z+4*q+2*w ≤ 6*t-r) :
    area p q z w < second t r := by
  have h₁ : q*z ≤ (6*t-r-p-2*w)^2/16 := by
    have he : z+4*q ≤ 6*t-r-p-2*w := by linarith
    nlinarith only [sq_nonneg (z-4*q),mul_self_le_mul_self (by linarith : 0 ≤ z+4*q) he]
  have h₂ := mul_nonneg (show 0 ≤ 4*t-r-2*p-w by linarith)
    (show 0 ≤ 3*p+w-2*t by linarith)
  apply lt_of_le_of_lt _ (gap_quad ht hr p)
  unfold area
  linarith only [h₁,h₂]

namespace Case
variable (h : Case t r p q z w)
include h

theorem extras_not_both (h₁ : 0 < extra t p q z w) (h₂ : 0 < extra t w z q p) : False := by
  rw [extra_pos] at h₁ h₂
  have hp : p < t := by linarith [h.lt]
  have hw : w < t := by linarith [h.le,h.hw]
  have hq : q ≤ 4*t/9 := by linarith [h.third,h.hw]
  have hz : z ≤ 4*t/9 := by linarith [h.third]
  have ha := h.high
  unfold area at ha
  nlinarith only [ha,sq_pos_of_pos h.tpos,mul_le_mul hp.le hw.le
    (h.hp.le.trans h.hw) h.tpos.le,mul_le_mul hq hz h.hz (by linarith [h.tpos] : 0 ≤ 4*t/9)]

theorem extra_left (he : 0 < extra t p q z w)
    (hs : r ≤ 2*max (t-(q+w)/2) 0 + 2*max (t-(p+z)/2) 0 + 2*extra t p q z w) : False := by
  obtain ⟨hu,hv⟩ := extra_pos.mp he
  have hp : p < t := by linarith [h.lt]
  have h₀ : 2*p+w ≤ 4*t-r := by
    rcases le_or_gt w (2*t-r) with hh|hh
    · linarith
    · exact (h.first_probe hh).2
  have h₁ : extra t p q z w ≤ t-(3*q+w)/2 :=
    max_le (sub_le_sub_left (le_max_right ..) _) (by linarith)
  rw [max_eq_left (by linarith [h.hq] : 0 ≤ t-(q+w)/2),
    max_eq_left (by linarith [h.lt] : 0 ≤ t-(p+z)/2)] at hs
  exact (bad_quad h.tpos h.ht h.third (h.hp.trans_le h.hw) h.hq h.hz h₀
    (by linarith only [hs,h₁])).not_ge h.h₂

theorem extra_right (he : 0 < extra t w z q p)
    (hs : r ≤ 2*max (t-(q+w)/2) 0 + 2*max (t-(p+z)/2) 0 + 2*extra t w z q p) : False := by
  obtain ⟨hu,hv⟩ := extra_pos.mp he
  have hw : w < t := by linarith [h.le,h.hw]
  have h₀ : 2*w+p ≤ 4*t-r := by linarith [h.hw,h.ht]
  have h₁ : extra t w z q p ≤ t-(3*z+p)/2 :=
    max_le (sub_le_sub_left (le_max_right ..) _) (by linarith)
  rw [max_eq_left (by linarith [h.hw,h.le] : 0 ≤ t-(q+w)/2),
    max_eq_left (by linarith [h.lt,h.hw] : 0 ≤ t-(p+z)/2)] at hs
  have hh := bad_quad h.tpos h.ht (by linarith [h.third,h.hw] : 2*t < 3*w) h.hp
    h.hz h.hq h₀ (by linarith only [hs,h₁])
  have ha := h.h₂
  unfold area at ha hh
  linarith only [ha,hh]

end Case
end Broadcast.Plane.Test
end
