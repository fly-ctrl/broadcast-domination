import Broadcast.Sieve
import Broadcast.AttainG
import Broadcast.Rolled
/-! The list of maximizers. The first two alternatives use exactly
the tie conventions of §§4 and 28. -/
namespace Broadcast.Grid.Index
variable {t r : ℕ} {p q z w : ℤ}

def Listed (t r : ℕ) (p q z w : ℤ) :=
  (H₂ t r ≤ H₁ t r ∧ First t r p q z w ∧ q*z=F r) ∨
  (H₁ t r ≤ H₂ t r ∧ ∃ j, Second t r p q z w j ∧ Near t r j) ∨ Extra t r p q z w

theorem First.widths (h : First t r p q z w) (hr : 3 ≤ r) (he : q*z=F r) :
    (q=half r ∧ z=half r) ∨ (q=half r-1 ∧ z=half r+1) ∨
      (q=half r+1 ∧ z=half r-1) := by
  obtain ⟨_,_,ha,hb,h₁,h₂,h₃⟩ := h
  have hs : 1 ≤ (r/2)^2 := by
    have hx : 1 ≤ r/2 := by omega
    nlinarith
  have hu : (half r)^2-1 ≤ q*z := by
    rw [he,half,F,show (r:ℤ)/2=(r/2:ℕ) by omega]
    split
    · push_cast; omega
    · rw [Int.natCast_sub hs]; push_cast; omega
  have hf : q+z=2*half r := by
    by_contra! hn
    have hl : q+z ≤ 2*half r-2 := by unfold half at *; omega
    have hh : 2 ≤ half r := by unfold half at *; omega
    linarith only [hu,hh,pow_le_pow_left₀ (show 0 ≤ q+z by omega) hl 2,sq_nonneg (q-z)]
  have hl : (q-half r)^2 ≤ 1 := by
    rw [show z=2*half r-q by omega] at hu
    linarith only [hu]
  rw [← one_pow 2, sq_le_sq,abs_one,abs_le] at hl
  omega

theorem First.cover (h : First t r p q z w) (hr : Range t r) : Covers t r (form p q z w) := by
  obtain ⟨rfl,rfl,ha,hb,hs,hq,hz⟩ := h
  exact (gap_family hr hb ha (by omega) hz hq).2.1

theorem Extra.correct (h : Extra t r p q z w) :
    Covers t r (form p q z w) ∧ H p q z w = best t r := by
  obtain ⟨rfl,h⟩ := h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl|rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨nine_3_2_1,by decide⟩
  · exact ⟨nine_4_4_1,by decide⟩
  · exact ⟨nine_4_4_3,by decide⟩
  · exact ⟨nine_5_4_1,by decide⟩
  · exact ⟨nine_15_14_9,by decide⟩
  · exact ⟨nine_16_15_10,by decide⟩

theorem Listed.correct (h : Listed t r p q z w) (hr : Range t r) :
    Covers t r (form p q z w) ∧ H p q z w = best t r := by
  rcases h with ⟨hm,hg,hf⟩|⟨hm,j,hj,hn⟩|he
  · exact ⟨hg.cover hr,by rw [hg.score,hf,best,max_eq_left hm,H₁]⟩
  · refine ⟨?_,by rw [hj.score,(best_score t r j).2.mpr hn,best,max_eq_right hm]⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hj
    exact cover₂ hr hm hn
  · exact he.correct

theorem Families.listed (h : Families t r p q z w) (hm : best t r ≤ H p q z w) :
    Listed t r p q z w := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hm
  rcases h with ha|⟨j,hj⟩
  · have he := h₁.antisymm ha.opt
    refine .inl ⟨h₂.trans ha.opt,ha,?_⟩
    rw [ha.score,H₁] at he; omega
  · exact .inr (.inl ⟨h₁.trans hj.opt,j,hj,(best_score t r j).2.mp
      (hj.score.symm.trans (hj.opt.antisymm h₂))⟩)

end Broadcast.Grid.Index
