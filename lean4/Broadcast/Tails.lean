import Broadcast.PairBound
/-! A uniform lower bound on the average square overlap if 3p ≤ 2t.
No real integrals or rounding of the transition layers is needed. -/
open Finset
namespace Broadcast.Grid.Index
variable {t r : ℕ} {p q z w : ℤ}

def tail (r i : ℕ) := max 0 ((r:ℤ)-3-6*i)
theorem tail_cost (r : ℕ) : 12*(∑ i ∈ range r, tail r i) ≤ (r:ℤ)^2 := by
  let n := (r+3)/6
  have he : ∑ i ∈ range r, tail r i = ∑ i ∈ range n, ((r:ℤ)-3-6*i) := by
    rw [← sum_subset (f:=tail r) (range_mono (show n ≤ r by unfold n; omega)) (by
      intro i _ hi; rw [mem_range] at hi
      dsimp [n] at hi; unfold tail; omega)]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    dsimp [n] at hi
    unfold tail; omega
  have hf (m : ℕ) : ∑ i ∈ range m, ((r:ℤ)-3-6*i) = m*((r:ℤ)-3*m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih]; push_cast; ring
  rw [he,hf]
  linarith only [sq_nonneg ((r:ℤ)-6*n)]

def tangent (t r : ℕ) := 24*(t:ℤ)-19*r

theorem mean_side (hr : r ≤ t) (hp : 3*p ≤ 2*t) :
    (r:ℤ)*tangent t r ≤ 18*∑ i ∈ range r, side t r p i := by
  have hi (i : ℕ) (hh : i ∈ range r) :
      18*D t r-12*t ≤ 18*side t r p i+6*tail r i+6*tail r (r-1-i) := by
    rw [mem_range] at hh
    simp only [side,abs_eq_max_neg,tail]
    omega
  have hh := sum_le_sum hi
  rw [sum_const,nsmul_eq_mul,card_range,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
      ← mul_sum,sum_range_reflect] at hh
  unfold D at hh
  unfold tangent
  linarith only [hh,tail_cost r]

theorem Case.shortfall (h : Case t r p q z w) (hp : 3*p ≤ 2*t) :
    (tangent t r)^2 ≤ 108*excess t r (H p q z w) := by
  have ht : 0 ≤ tangent t r := by unfold tangent; have := h.ht; omega
  have hm := mul_le_mul_of_nonneg_left (mean_side h.ht hp) ht
  have hi (i : ℕ) (_ : i ∈ range r) :
      36*tangent t r*side t r p i ≤ 324*(side t r p i)^2+(tangent t r)^2 := by
    linarith only [sq_nonneg (18*side t r p i-tangent t r)]
  have hh := sum_le_sum hi
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_range] at hh
  have hb := h.pair_bound
  unfold cost at hb
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<r by have := h.hr; omega)
  linarith only [hh,hb,hm]

/-- The weaker of the two large-parameter area thresholds from §27,
with the true scale t, before the interval relaxation in the article. -/
def Threshold (t r : ℕ) (m : ℤ) :=
  9*(C t r)^2-10*C t r-256-4*t < 64*m

theorem slack {m : ℤ} (ht : 64 ≤ t) (hr : r ≤ t) (hh : Threshold t r m) :
    108*excess t r m < (tangent t r)^2 := by
  let f : ℤ := (t:ℤ)-r
  have h₁ : 0 ≤ f := by unfold f; omega
  have h₂ : f ≤ t := by unfold f; omega
  have hu := mul_nonneg (show 0 ≤ (t:ℤ)-64 by omega) (show 0 ≤ 49*(t:ℤ)+382 by omega)
  have hv := mul_nonneg h₁ (show 0 ≤ 502*(t:ℤ)-407*f-810 by omega)
  have he : (r:ℤ) = (t:ℤ)-f := by unfold f; ring
  unfold Threshold C at hh
  unfold excess D tangent
  rw [he] at hh ⊢
  linarith only [hh,hu,hv]

theorem Case.third (h : Case t r p q z w) (ht : 64 ≤ t) (hh : Threshold t r (H p q z w)) :
    2*(t:ℤ) < 3*p := lt_of_not_ge fun he => (slack ht h.ht hh).not_ge (h.shortfall he)

end Broadcast.Grid.Index
