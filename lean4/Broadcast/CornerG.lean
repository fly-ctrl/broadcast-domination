import Broadcast.CompassG
/-! An integral corner in place of a rounded midpoint. For long
vectors this works even when a span is exactly twice the strength. -/
open Finset
namespace Broadcast.Grid.Index
variable {t r : ℕ} {p q z w x y : ℤ}

namespace Case
variable (h : Case t r p q z w)
include h

theorem corner (hxy : x%2=y%2) (h₁ : t ≤ x+p) (h₂ : x+t ≤ 2*p)
    (h₃ : t ≤ y+w) (h₄ : y+t ≤ 2*w) (h₅ : y+t ≤ 2*q+w ∨ x+t ≤ 2*p-z)
    (h₆ : x+t ≤ p+z ∨ t ≤ y+w-q) :
    (r:ℤ) ≤ remn t y + remn t (p-x) + remn t (z+x) + remn t (q+w-y) := by
  have he := h.test {(0,0),(1,0),(0,1),(1,1)} hxy (by
    intro i j k
    have b₁ := k.NW h.toNormal (-1) 0 (by linarith only [h₁])
    have b₂ := k.SE h.toNormal 2 0 (by linarith only [h₂])
    have b₃ := k.SW h.toNormal 0 (-1) (by linarith only [h₃])
    have b₄ := k.NE h.toNormal 0 2 (by linarith only [h₄])
    have b₅ : i < 2 ∨ j ≠ 1 := by
      rcases h₅ with ha|ha
      · have := k.NE h.toNormal 2 1 (by linarith only [ha]); omega
      · have := k.SE h.toNormal 2 1 (by linarith only [ha]); omega
    have b₆ : i ≠ 1 ∨ -1 < j := by
      rcases h₆ with hc|hc
      · have := k.SE h.toNormal 1 (-1) (by linarith only [hc]); omega
      · have := k.SW h.toNormal 1 (-1) (by linarith only [hc]); omega
    simp only [mem_insert,mem_singleton,Prod.mk.injEq]
    omega)
  norm_num [sum_insert,light] at he
  have ha : beam t x y 0 0 ≤ remn t y := beam_le (by omega)
  have hb : beam t x y p q ≤ remn t (p-x) := beam_le (by omega)
  have hc : beam t x y (-z) w ≤ remn t (z+x) := beam_le (by omega)
  have hd : beam t x y (p-z) (q+w) ≤ remn t (q+w-y) := beam_le (by omega)
  linarith only [he,ha,hb,hc,hd]

theorem spans (hd : (D t r)^2 < H p q z w) (hw : w ≤ D t r) :
    D t r < p+z ∧ D t r < q+w := by
  have hw' := h.hp.le.trans h.hw
  have hd' := h.dpos
  unfold H at hd
  constructor
  · by_contra! hx
    nlinarith only [hd,mul_le_mul_of_nonneg_left hw h.hp.le,
      mul_le_mul_of_nonneg_right (h.le.trans h.short) h.hz,mul_le_mul_of_nonneg_left hx hd'.le]
  · by_contra! hy
    nlinarith only [hd,mul_le_mul_of_nonneg_right h.short hw',
      mul_le_mul_of_nonneg_left (h.lt.le.trans h.short) h.hq,mul_le_mul_of_nonneg_left hy hd'.le]

theorem long_sum (hd : (D t r)^2 < H p q z w) (hp : (t:ℤ) < p) :
    w ≤ D t r ∧ p+q+z+w ≤ C t r := by
  have hw : w ≤ D t r := le_of_not_gt fun ha => hp.not_ge (h.tall ha)
  refine ⟨hw,?_⟩
  obtain ⟨hu,hv⟩ := h.spans hd hw
  have := h.hw; have := h.hq; have := h.lt; have := h.le; have := h.hr
  unfold D at hw hu hv
  unfold C
  by_cases hb : 2*(t:ℤ) ≤ p+z
  · have he := h.corner (x:=p-t) (y:=(t:ℤ)-p%2) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    unfold remn at he
    omega
  · have he := h.corner (x:=p-t+p%2) (y:=(t:ℤ)) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    unfold remn at he; omega

theorem short_sum (hd : (D t r)^2 < H p q z w) (hp : p ≤ t) (hu : 2*(t:ℤ) < 3*p)
    (hh : 9*(t:ℤ)^2 < 8*H p q z w) (hg : D t r < w → 2*(q+w) ≤ C t r) :
    p+q+z+w ≤ C t r := by
  have hw := h.hw; have hq := h.hq; have hz := h.hz
  have hle := h.le; have hlt := h.lt; have hr := h.hr
  have h₁ : (t:ℤ) ≤ w ∨ 2*(t:ℤ) < 2*p+z ∧ 2*t ≤ 2*w+q := by
    by_cases hb : (t:ℤ) ≤ w
    · exact Or.inl hb
    right
    have he : 0 ≤ p := by omega
    have h₀ := mul_le_mul_of_nonneg_left (le_of_not_ge hb) he
    unfold H at hh
    constructor
    · by_contra! ha
      nlinarith only [hh,h₀,mul_le_mul_of_nonneg_right hle hz,
        mul_le_mul_of_nonneg_left ha he,sq_nonneg (4*p-3*(t:ℤ))]
    · by_contra! ha
      have h₃ := mul_le_mul_of_nonneg_right hw (he.trans hw)
      nlinarith only [hh,h₃,mul_le_mul_of_nonneg_left (hlt.le.trans hw) hq,
        mul_le_mul_of_nonneg_left ha.le (he.trans hw),sq_nonneg (w-t),sq_nonneg (t:ℤ)]
  let y := min (t:ℤ) (q+w-t)
  let x := (t:ℤ)-p+(y-((t:ℤ)-p))%2
  have he := h.corner (x:=x) (y:=y) (by unfold x; omega) (by unfold x; omega)
    (by unfold x; omega) (by unfold y; omega) (by unfold y; omega) (by unfold y; omega)
    (by unfold x y; omega)
  dsimp only [x,y,remn] at he
  have hv : q+w ≤ 2*(t:ℤ) ∨ D t r < p+z := by
    by_cases hb : w ≤ D t r
    · exact .inr (h.spans hd hb).1
    · have := hg (not_le.mp hb); unfold C at this; omega
  unfold D at hv
  unfold C
  omega

end Case
end Broadcast.Grid.Index
