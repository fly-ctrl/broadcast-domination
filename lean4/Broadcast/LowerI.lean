import Broadcast.FirstI
import Broadcast.SmallI
import Broadcast.TallI
/-! The standard denominator is an upper bound on every primitive
projection, with no finiteness restriction on either coordinate. -/
namespace Broadcast.Grid.Index
variable {t r : ℕ} {p q z w : ℤ} {T : Set Pt}

theorem Range.safe (h : Range t r) : (D t r)^2 ≤ target t r :=
  (safe₁ h.hr t).trans (targets t r).1

theorem Range.target_pos (h : Range t r) : 0 < target t r :=
  lt_of_lt_of_le (by have := h.dpos; positivity) h.safe

theorem Families.standard_bound (h : Families t r p q z w)
    (hr : 2 ≤ r) (he : Eligible p q z w) : H p q z w ≤ target t r := by
  rcases h with h|⟨j,h⟩
  · exact (h.standard_bound hr he).trans (targets t r).1
  · exact (h.standard_bound he).trans (targets t r).2.1

theorem Case.away (h : Case t r p q z w) (hm : target t r < H p q z w) :
    Close t r (H p q z w) := by
  rcases lt_or_ge t 64 with ht|ht
  · obtain ⟨he,_,hc,_⟩ := (h.toRange.finite ht).1
    have := h.even
    unfold Close at *
    omega
  · exact h.toRange.close₁ ht ((targets t r).1.trans hm.le)

theorem Case.standard_bound (h : Case t r p q z w) (he : Eligible p q z w) :
    H p q z w ≤ target t r := by
  by_contra! hm
  have hd := h.toRange.safe.trans_lt hm
  rcases eq_or_lt_of_le h.hr with hr|hr
  · subst r
    have := h.upper; rw [two_value h.toRange] at this; omega
  by_cases ht : 22 ≤ t
  · have hs := h.project_gate ht hd (gate_I hm)
    rcases le_or_gt w (D t r) with hw|hw
    · exact hm.not_ge (((h.low hw hs.1 (h.away hm)).standard_bound h.hr he).trans (targets t r).1)
    · exact hm.not_ge (h.tall_I he ht hs hw)
  rcases le_or_gt p (t:ℤ) with hp|hp
  · obtain ⟨hh,_,_,hb⟩ := (h.toRange.finite (by omega)).1
    have := h.even
    have hf := hb (by omega) hr
    rcases (h.small hr (by omega) hp (by omega)).2 with ha|ha
    · exact hm.not_ge (ha.standard_bound h.hr he)
    · exact hm.not_ge ha.below
  · obtain ⟨hw,hs⟩ := h.long_sum hd hp
    exact hm.not_ge (((h.low hw hs (h.away hm)).standard_bound h.hr he).trans (targets t r).1)

theorem necessary_I (h : Range t r) (hs : Standard T) (hc : Covers t r T) :
    2/(target t r:ℝ) ≤ density T := by
  obtain ⟨p,q,z,w,ha,he,hf⟩ := standard_reduce h hs hc
  have h₁ : (0:ℝ) < H p q z w := by exact_mod_cast ha.toNormal.pos
  have h₂ : (0:ℝ) < target t r := by exact_mod_cast h.target_pos
  rw [hf,div_le_div_iff₀ h₂ h₁]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha.standard_bound he) (by norm_num)

end Broadcast.Grid.Index
