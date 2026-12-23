import Broadcast.CornerG
/-! The first necessary projection on tall bases. -/
namespace Broadcast.Grid.Index
variable {t r : ℕ} {p q z w : ℤ}

def High (t r : ℕ) (m : ℤ) := 4*(t:ℤ)^2+(D t r)^2-2*r+2 < 4*m

theorem High.strong {m : ℤ} (h : High t r m) : (C t r)^2 < 8*m := by
  unfold High D at h
  unfold C
  linarith only [h,sq_nonneg ((r:ℤ)-2)]

theorem High.square {m : ℤ} (h : High t r m) (hr : r ≤ t) : 9*(t:ℤ)^2 < 8*m := by
  have hh := h.strong
  unfold C at hh
  linarith only [hh,pow_le_pow_left₀ (show (0:ℤ) ≤ 3*t by omega)
    (show 3*(t:ℤ) ≤ 4*t-r by omega) 2]

structure Large (t r : ℕ) (p q z w : ℤ) : Prop extends Case t r p q z w where
  start : 10 ≤ t
  hd : (D t r)^2 < H p q z w
  big : High t r (H p q z w)
  third' : 2*(t:ℤ) < 3*p

namespace Large
variable (h : Large t r p q z w)
include h

theorem height : w < 2*(t:ℤ) := by
  by_contra! hw
  have hp := h.short; have hu := h.third'
  have hq := h.hq; have hz := h.hz; have hr := h.hr
  have hw' := h.spread hu h.hd
  have hb := h.tall (by unfold D; omega)
  have he := h.ray (x:=(t:ℤ)-p) (y:=(t:ℤ)-p%2) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (.inr (by have := h.le; omega))
  unfold remn at he; unfold D at hw'
  omega

theorem not_flat (hw : D t r < w) (hp : p=t) (hq : q=0) : False := by
  have hr := h.hr; have ht := h.ht
  have hs := h.start; have hz := h.hz
  have hw' := h.height
  have h₁ := h.dmin
  have he := h.ray (x:=(w-t)%2) (y:=w-t) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold remn at he
  have hh := h.hd
  have hb := h.big
  unfold High H at hb
  unfold H at hh
  rw [hp,hq,zero_mul,add_zero] at hh hb
  have hf : w ≤ D t r + 1 := by unfold D at *; omega
  have hd : D t r=t := by
    by_contra! hn
    nlinarith only [hh,mul_le_mul (show (t:ℤ) ≤ D t r-1 by omega) hf
      (by omega : 0 ≤ w) (by omega : 0 ≤ D t r-1)]
  rw [hd] at hb hf
  nlinarith only [hb,mul_le_mul_of_nonneg_left hf (Int.natCast_nonneg t),
    show (10:ℤ) ≤ t by omega,show (r:ℤ) ≤ t by omega,sq_nonneg ((t:ℤ)-5)]

theorem ray_point (hw : D t r < w) :
    ∃ x y : ℤ, x%2=y%2 ∧ 0 ≤ x ∧ p+x ≤ t ∧ x+t ≤ 2*p ∧
      t ≤ x+p+z ∧ w-t ≤ y ∧ y ≤ t ∧ y+t ≤ q+w ∧ t ≤ y+w-q := by
  have hp := h.tall hw
  have hq := h.hq; have hz := h.hz; have hle := h.le
  have hw' := h.height
  have h₁ := h.dmin
  have h₂ := h.third'
  by_cases h₀ : q=0
  · have hn : p ≠ t := fun he => h.not_flat hw he h₀
    have := h.hpq; have := h.hzw
    refine ⟨max ((w-t)%2) ((t:ℤ)-p-z),w-t,?_⟩
    omega
  · let x := max 0 ((t:ℤ)-p-z)
    let a := max (w-t) ((t:ℤ)+q-w)
    refine ⟨x,a+(x-a)%2,?_⟩
    dsimp only [x,a]; omega

theorem first (hw : D t r < w) : 2*p+w ≤ C t r := by
  obtain ⟨x,y,he,ha,hb,hc,hd,hf,hg,hi,hj⟩ := h.ray_point hw
  have := h.hq; have := h.dmin
  have hh := h.ray he hd (by omega) hc (by omega) hi (by omega) (.inr hj)
  unfold remn at hh; unfold C; omega

end Large
end Broadcast.Grid.Index
