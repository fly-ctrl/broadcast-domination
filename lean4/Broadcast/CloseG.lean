import Broadcast.Middle
import Broadcast.SecondOpt
import Broadcast.DemandTwo
/-! The quantitative separation statement (§28), and the exact
structure for t ≥ 22 or a long shortest vector. -/
namespace Broadcast.Grid.Index
variable {t r : ℕ} {p q z w m : ℤ}

theorem Range.approx (h : Range t r) (hm : 16*H₂ t r ≤ 16*m+t) :
    Threshold t r m := by
  have he := loss₂ t r
  have hh : (3*N t r-16*d t r)^2 ≤ 64 := by
    rw [← show (8:ℤ)^2=64 by decide,sq_le_sq,abs_of_pos (by decide : 0<(8:ℤ)),abs_le]
    exact near_d ..
  unfold Threshold
  rcases even_or_odd t r with hh'|hh' <;> rw [hh'] at he <;>
    linarith only [hh,he,hm,h.cpos]

theorem Range.exact_loss (h : Range t r) (ht : 22 ≤ t) (hm : H₂ t r ≤ m) :
    loss t r m < 2*N t r+7 := by
  have he := loss_at t r
  have hn := h.nlarge ht
  unfold loss at *
  linarith only [he,hm,hn]

theorem Range.approx_loss (h : Range t r) (ht : 64 ≤ t) (hm : 16*H₂ t r ≤ 16*m+t) :
    loss t r m < 2*N t r+7 := by
  have hn : 3*(t:ℤ) ≤ 2*N t r := by have := h.cmin; unfold N M e; omega
  have he := loss_at t r
  unfold loss at *
  linarith only [he,hm,hn,show (64:ℤ) ≤ t by omega]

def Families (t r : ℕ) (p q z w : ℤ) :=
  First t r p q z w ∨ ∃ j, Second t r p q z w j

theorem Families.opt (h : Families t r p q z w) : H p q z w ≤ best t r := by
  rcases h with h|⟨j,h⟩
  · exact h.opt.trans (le_max_left ..)
  · exact h.opt.trans (le_max_right ..)

theorem Case.separation (h : Case t r p q z w) (ht : 64 ≤ t)
    (hd : (D t r)^2 < H p q z w) (hm : 16*best t r ≤ 16*H p q z w+t) :
    Families t r p q z w := by
  have h₁ : 16*H₁ t r ≤ 16*H p q z w+t := by unfold best at hm; omega
  have h₂ : 16*H₂ t r ≤ 16*H p q z w+t := by unfold best at hm; omega
  have hs := h.projections ht hd (h.toRange.approx h₂)
  rcases le_or_gt w (D t r) with hw|hw
  · exact .inl (h.low hw hs.1 (h.toRange.near_close ht h₁))
  · exact .inr (h.long_second hs hw (by omega) (h.toRange.approx_loss ht h₂))

theorem Range.strict (_h : Range t r) (hr : 3 ≤ r) : (D t r)^2 < best t r := by
  have hh : 0 < F r := by
    by_cases hr' : r=3
    · rw [hr']; decide
    have hl : 2 ≤ r/2 := by omega
    have : 4 ≤ (r/2)^2 := by nlinarith
    simp only [F]; split <;> omega
  exact lt_of_lt_of_le (by unfold H₁; omega) (le_max_left ..)

theorem Case.forced (h : Case t r p q z w) (hr : 3 ≤ r)
    (hm : best t r ≤ H p q z w) (hl : 22 ≤ t ∨ (t:ℤ)<p) :
    Families t r p q z w := by
  have h₁ := (le_max_left (H₁ t r) (H₂ t r)).trans hm
  have h₂ := (le_max_right (H₁ t r) (H₂ t r)).trans hm
  have hd := (h.toRange.strict hr).trans_le hm
  rcases hl with ht|hp
  · have hs := h.project_gate ht hd (.inl h₂)
    rcases le_or_gt w (D t r) with hw|hw
    · exact .inl (h.low hw hs.1 (h.toRange.close h₁))
    · exact .inr (h.long_second hs hw ht (h.toRange.exact_loss ht h₂))
  · obtain ⟨hw,hs⟩ := h.long_sum hd hp
    exact .inl (h.low hw hs (h.toRange.close h₁))

end Broadcast.Grid.Index
