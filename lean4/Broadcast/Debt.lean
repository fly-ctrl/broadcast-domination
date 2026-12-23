import Broadcast.TinyLoss
import Broadcast.CoprimeGap
/-! The loss after using the special r=12 rule is small enough
both for the overlap argument and for comparison to lower sums. -/
namespace Broadcast.Grid.Index
variable {t r : ℕ} {m : ℤ}

theorem raw_bound (hr : 38 ≤ half r) (t : ℕ) : raw t r < half r := (near_x t r).gap hr

theorem normal_debt (hr : 38 ≤ half r) (t : ℕ) : debt t r < half r := by
  rw [debt]
  split
  · omega
  · exact raw_bound hr t

theorem full_cost (hr : 2 ≤ r) (t : ℕ) : debt t r ≤ raw t r := by
  rcases lt_or_ge (half r) 38 with h|h
  · exact (tiny hr h t).1
  · rw [debt,if_neg (by unfold six; unfold half at h; omega)]

theorem below (hr : 2 ≤ r) (t : ℕ) : debt t r+(F (r-2):ℤ) ≤ (half r)^2 := by
  rcases lt_or_ge (half r) 38 with h|h
  · exact (tiny hr h t).2.1
  · have he : (F (r-2):ℤ) ≤ (half r-1)^2 := by
      rw [show half r-1=((r-2)/2:ℕ) by unfold half; omega]
      exact_mod_cast (show F (r-2) ≤ ((r-2)/2)^2 by simp only [F]; split <;> omega)
    linarith only [he,normal_debt h t,h]

theorem safe₁ (hr : 2 ≤ r) (t : ℕ) : (D t r)^2 ≤ S₁ t r := by
  rw [S₁_eq,ideal]
  linarith only [below hr t,Int.natCast_nonneg (F (r-2))]

theorem Range.cost₁ (h : Range t r) (ht : 64 ≤ t) :
    debt t r ≤ D t r-half r-1 ∧ debt t r ≤ t := by
  have hp := h.ht; have hd := h.dmin
  rcases lt_or_ge (half r) 38 with hh|hh
  · obtain hh'|⟨ha,hb⟩ := (tiny h.hr hh t).2.2
    · unfold half at *; omega
    · unfold D half at *; omega
  · have he := normal_debt hh t
    unfold half at *; omega

theorem Range.close₁ (h : Range t r) (ht : 64 ≤ t) (hm : S₁ t r ≤ m) : Close t r m := by
  have := (h.cost₁ ht).1; rw [S₁_eq] at hm
  unfold Close; omega

theorem Range.ratio_I (h : Range t r) (ht : 64 ≤ t) (hh : 64*S₁ t r ≤ 9*(C t r)^2) :
    13*C t r < 40*t := by
  by_contra! ha
  have hr := h.ht
  have he := (h.cost₁ ht).2
  have hf : (r:ℤ)^2-2*r ≤ 4*(half r)^2 := by
    have hg : (r:ℤ) = 2*half r ∨ (r:ℤ) = 2*half r+1 := by unfold half; omega
    rcases hg with hg|hg <;> rw [hg] <;> nlinarith [show 0 ≤ half r by unfold half; omega]
  have hu := h.cmin
  have hb := mul_nonneg (show 0 ≤ 13*C t r-40*t by omega)
    (show 0 ≤ 17*C t r-40*t by omega)
  have hc := mul_nonneg (show 0 ≤ C t r-192 by omega) (show 0 ≤ 7*C t r by omega)
  rw [S₁_eq,ideal,D_eq] at hh
  rw [r_eq t r] at hf
  linarith only [hh,ha,hb,hc,hf,he,hu,show (64:ℤ) ≤ t by omega]

end Broadcast.Grid.Index
