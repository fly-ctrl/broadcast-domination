import Broadcast.RayG
/-! Quadratic obstructions to the two kinds of interference at
the vertical projection. -/
namespace Broadcast.Grid.Index
variable {t r : ℕ} {p q z w : ℤ}

theorem High.extra {m : ℤ} (h : High t r m) (ht : 10 ≤ t) (hr : r ≤ t) :
    (3*C t r-2*t)*(14*t-C t r) < 64*m := by
  unfold High D at h
  unfold C
  let f := (t:ℤ)-r
  have ha := mul_nonneg (show 0 ≤ (t:ℤ)-10 by omega) (show 0 ≤ 3*(t:ℤ)-2 by omega)
  have hb := mul_nonneg (show 0 ≤ f by unfold f; omega) (show 0 ≤ 6*(t:ℤ)+19*f+32 by unfold f; omega)
  dsimp [f] at hb
  linarith only [h,ha,hb]

namespace Large
variable (h : Large t r p q z w)
include h

theorem screen (hw : D t r < w) : (t:ℤ) ≤ p+z ∨ 2*t ≤ 3*w-2*q := by
  by_contra! hh
  obtain ⟨hu,hv⟩ := hh
  have hf := h.first hw
  have hl := h.le
  have hp := h.hp
  have hc := h.cmin; have hd := h.cmax
  have hd' := h.tall hw
  have ha : H p q z w ≤ p*(w+(t:ℤ)-p) := by
    unfold H
    linarith only [mul_le_mul_of_nonneg_right hl h.hz,mul_le_mul_of_nonneg_left hu.le hp.le]
  have hb := h.big.extra h.start h.ht
  rcases le_total (8*p) (3*C t r-2*t) with hg|hg
  · have h₁ := mul_nonneg (sub_nonneg.mpr hg)
      (show 0 ≤ 42*(t:ℤ)-3*C t r-8*p by omega)
    have h₂ := mul_le_mul_of_nonneg_left (show 3*w ≤ 2*t+2*p by omega) hp.le
    linarith only [ha,hb,h₁,h₂]
  · have h₁ := mul_nonneg (sub_nonneg.mpr hg)
      (show 0 ≤ 24*p+C t r-14*t by omega)
    have h₂ := mul_le_mul_of_nonneg_left hf hp.le
    linarith only [ha,hb,h₁,h₂]

theorem one : C t r < 2*p+z+w := by
  by_contra! he
  have hh := h.big.strong
  unfold H at hh
  linarith only [hh,mul_le_mul_of_nonneg_left he h.hp.le,mul_le_mul_of_nonneg_right h.le h.hz,
    sq_nonneg (4*p-C t r)]

theorem two (hw : D t r < w) (hx : 2*p+z < 2*t) : 2*(t:ℤ) ≤ 2*q+w := by
  by_contra! hy
  have hp := h.third'
  have h₁ := mul_le_mul (show 2*q ≤ 2*t-w-1 by omega) (show z ≤ 2*t-2*p-1 by omega)
    h.hz (by have := h.hq; omega)
  have hf := h.first hw
  have h₂ := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*p-(t:ℤ) by omega)
  have hh := h.big
  unfold High H D at hh
  unfold C at hf h₂
  linarith only [hh,h₁,h₂,hf,sq_nonneg (4*p-(4*t-r:ℤ))]

end Large
end Broadcast.Grid.Index
