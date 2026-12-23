import Broadcast.Projections
/-! Sharp loss away from the long equal sides in §28. -/
namespace Broadcast.Grid.Index
variable {t r : ℕ} {p q z w : ℤ}

def half (r : ℕ) : ℤ := (r:ℤ)/2
def ideal (t r : ℕ) := (D t r)^2+(half r)^2
def Close (t r : ℕ) (m : ℤ) := 2*(ideal t r-m) < 2*(D t r-half r)-1

theorem Range.far (h : Range t r) : 2 ≤ D t r - half r := by
  have := h.lower; have := h.ht; have := h.dmin
  unfold half; omega

theorem Range.ideal_le (h : Range t r) : ideal t r ≤ H₁ t r + 1 := by
  have hr := h.hr
  have hs : 1 ≤ (r/2)^2 := by
    have hh : 1 ≤ r/2 := by omega
    nlinarith
  unfold ideal half H₁ F
  rw [show (r:ℤ)/2=(r/2:ℕ) by omega]
  dsimp only
  split
  · simp
  · rw [Int.natCast_sub hs]; push_cast; omega

theorem Range.close (h : Range t r) {m : ℤ} (hm : H₁ t r ≤ m) : Close t r m := by
  have := h.far
  have := h.ideal_le
  unfold Close; omega

theorem Range.near_close (h : Range t r) (ht : 64 ≤ t) {m : ℤ}
    (hm : 16*H₁ t r ≤ 16*m+t) : Close t r m := by
  have := h.ideal_le; have := h.dmin; have := h.ht
  unfold Close half; omega

def First (t r : ℕ) (p q z w : ℤ) :=
  p=D t r ∧ w=D t r ∧ 0 ≤ q ∧ 0 ≤ z ∧ q+z ≤ r ∧ q%2=r%2 ∧ z%2=r%2

theorem First.score (h : First t r p q z w) : H p q z w = (D t r)^2+q*z := by
  rw [H,h.1,h.2.1,sq]

theorem First.opt (h : First t r p q z w) : H p q z w ≤ H₁ t r := by
  rw [h.score,H₁]
  obtain ⟨_,_,ha,hb,hs,hq,hz⟩ := h
  have hh := product_bound (r:=r) (a:=q.toNat) (b:=z.toNat) (by omega) (by omega) (by omega)
  apply add_le_add le_rfl
  simpa [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb] using Int.ofNat_le.mpr hh

theorem Case.low (h : Case t r p q z w) (hw : w ≤ D t r) (hs : p+q+z+w ≤ C t r)
    (hc : Close t r (H p q z w)) : First t r p q z w := by
  have hp := h.short; have hq := h.hq; have hz := h.hz
  have hl := h.le; have ht := h.lt; have hu := h.hw
  have he : p+q+z+w ≤ 2*(D t r + half r) := by
    have := h.hpq; have := h.hzw
    unfold D half; unfold C at hs
    omega
  have h₁ : 4*H p q z w ≤ (p+w)^2+(q+z)^2 := by
    unfold H
    linarith only [sq_nonneg (p-w),sq_nonneg (q-z)]
  have hh : p+w=2*D t r := by
    by_contra! hv
    unfold Close ideal at hc
    rcases le_total (p+w) (D t r+half r) with hm|hm
    · have h₂ := pow_le_pow_left₀ (by omega : 0 ≤ p+w) hm 2
      have h₃ := pow_le_pow_left₀ (by omega : 0 ≤ q+z) (show q+z ≤ p+w by omega) 2
      linarith only [h₁,h₂,h₃,hc,sq_nonneg (D t r-half r-1)]
    · have h₂ := pow_le_pow_left₀ (by omega : 0 ≤ q+z)
        (show q+z ≤ 2*(D t r+half r)-(p+w) by omega) 2
      have h₃ := mul_nonneg (show 0 ≤ 2*D t r-p-w-1 by omega)
        (show 0 ≤ p+w-2*half r-1 by have := h.toRange.far; omega)
      linarith only [h₁,h₂,h₃,hc]
  have := h.hpq; have := h.hzw
  unfold First D; unfold D at hh hw hp; unfold C at hs
  omega

end Broadcast.Grid.Index
