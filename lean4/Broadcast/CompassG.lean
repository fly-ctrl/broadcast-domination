import Broadcast.Tails
/-! Necessary inequalities from integer receiver tests. -/
open Finset
namespace Broadcast.Grid.Index
variable {t r : ℕ} {p q z w x y i j : ℤ}

namespace Hit
variable (h : Normal p q z w) (k : Hit t p q z w x y i j)
include h k

theorem NE (a b : ℤ) (hu : y+t ≤ a*q+b*w) : i < a ∨ j < b := by
  by_contra! hh
  exact k.yu.not_ge (hu.trans (add_le_add (mul_le_mul_of_nonneg_right hh.1 h.hq)
    (mul_le_mul_of_nonneg_right hh.2 (h.hp.le.trans h.hw))))

theorem SW (a b : ℤ) (hu : a*q+b*w ≤ y-t) : a < i ∨ b < j := by
  by_contra! hh
  exact k.yl.not_ge (le_trans (add_le_add (mul_le_mul_of_nonneg_right hh.1 h.hq)
    (mul_le_mul_of_nonneg_right hh.2 (h.hp.le.trans h.hw))) hu)

theorem SE (a b : ℤ) (hu : x+t ≤ a*p-b*z) : i < a ∨ b < j := by
  by_contra! hh
  exact k.xu.not_ge (hu.trans (sub_le_sub (mul_le_mul_of_nonneg_right hh.1 h.hp.le)
    (mul_le_mul_of_nonneg_right hh.2 h.hz)))

theorem NW (a b : ℤ) (hu : a*p-b*z ≤ x-t) : a < i ∨ j < b := by
  by_contra! hh
  exact k.xl.not_ge (le_trans (sub_le_sub (mul_le_mul_of_nonneg_right hh.1 h.hp.le)
    (mul_le_mul_of_nonneg_right hh.2 h.hz)) hu)

end Hit

def remn (t a : ℤ) := max 0 (t-a)
theorem beam_le {t a b d : ℤ} (h : d ≤ x-a ∨ d ≤ a-x ∨ d ≤ y-b ∨ d ≤ b-y) :
    beam t x y a b ≤ remn t d := by
  rw [beam_eq,remn,abs_eq_max_neg,abs_eq_max_neg]
  omega

namespace Case
variable (h : Case t r p q z w)
include h

theorem ray (hxy : x%2=y%2)
    (h₁ : t ≤ x+p+z) (h₂ : t ≤ x+2*p) (h₃ : x+t ≤ 2*p)
    (h₄ : t ≤ y+w) (h₅ : y+t ≤ q+w) (h₆ : y+t ≤ 2*w)
    (h₇ : x+t ≤ p+z ∨ t ≤ y+w-q) :
    (r:ℤ) ≤ remn t y + remn t (p-x) + remn t (p+x) + remn t (w-y) := by
  have he := h.test {(0,0),(1,0),(-1,0),(0,1)} hxy (by
    intro i j k
    have b₁ := k.NW h.toNormal (-1) 1 (by linarith only [h₁])
    have b₂ := k.NW h.toNormal (-2) 0 (by linarith only [h₂])
    have b₃ := k.SE h.toNormal 2 0 (by linarith only [h₃])
    have b₄ := k.SW h.toNormal 0 (-1) (by linarith only [h₄])
    have b₅ := k.NE h.toNormal 1 1 (by linarith only [h₅])
    have b₆ := k.NE h.toNormal 0 2 (by linarith only [h₆])
    have b₇ : i ≠ 1 ∨ -1 < j := by
      rcases h₇ with hc|hc
      · have := k.SE h.toNormal 1 (-1) (by linarith only [hc]); omega
      · have := k.SW h.toNormal 1 (-1) (by linarith only [hc]); omega
    simp only [mem_insert,mem_singleton,Prod.mk.injEq]
    omega)
  norm_num [sum_insert,light] at he
  have ha : beam t x y 0 0 ≤ remn t y := beam_le (by omega)
  have hb : beam t x y p q ≤ remn t (p-x) := beam_le (by omega)
  have hc : beam t x y (-p) (-q) ≤ remn t (p+x) := beam_le (by omega)
  have hd : beam t x y (-z) w ≤ remn t (w-y) := beam_le (by omega)
  linarith only [he,ha,hb,hc,hd]

theorem tall (hw : D t r < w) : p ≤ t := by
  by_contra! hp
  have hr := h.hr
  have he := h.ht
  have hq := h.hq; have hz := h.hz
  have h₀ := h.toNormal.hw
  unfold D at hw
  have hh := h.ray (x:=(w-t)%2) (y:=w-t) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (.inl (by omega))
  unfold remn at hh; omega

theorem spread (hp : 2*(t:ℤ) < 3*p) (hd : (D t r)^2 < H p q z w) : D t r+1 < 2*p := by
  by_contra! hn
  have ht := h.lower
  have hr := h.hr
  unfold D at hn
  have hb := h.minimum_charge (D t r-p) (by
    intro i hi
    simp only [side,D,abs_eq_max_neg]; omega) (by have := h.short; omega)
  unfold excess D at hb
  unfold D at hd
  have ha : (r:ℤ) ≤ (2*(t:ℤ)-r-p)+1 := by omega
  have hx := pow_le_pow_left₀ (Int.natCast_nonneg _) ha 2
  nlinarith only [hb,show (2*(t:ℤ)-r)^2+1 ≤ H p q z w by omega,hx,
    show 2 ≤ 2*(t:ℤ)-r-p by omega,sq_nonneg (2*(t:ℤ)-r-p-2)]

end Case
end Broadcast.Grid.Index
