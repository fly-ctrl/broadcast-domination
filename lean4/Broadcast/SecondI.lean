import Broadcast.LowerI
/-! Realization of the nearest coprime second score when it wins. -/
namespace Broadcast.Grid.Index
variable {t r : ℕ}

theorem S₂_score (t r) : score t r (round₂ t r) = S₂ t r := by
  rcases even_or_odd t r with he|he
  · rw [S₂_eq,secondScore,round₂,if_neg (by omega),if_neg (by omega)]
    unfold score N; rw [he]; ring
  · rw [round₂,if_pos he,S₂,if_pos he]; rfl

theorem S₂_eligible (t r) :
    Eligible (P₂ t r (round₂ t r)) (Q₂ t r (round₂ t r))
      (Z₂ t r (round₂ t r)) (W₂ t r (round₂ t r)) := by
  apply (Second.eligible_iff (t:=t) (r:=r) (j:=round₂ t r) ⟨rfl,rfl,rfl,rfl⟩).mpr
  unfold round₂
  split
  · left; assumption
  · exact .inr (near_j t r).1

theorem Range.large_fit (h : Range t r) (ht : 64 ≤ t)
    (h₁ : S₁ t r ≤ S₂ t r) (h₃ : S₃ t r ≤ S₂ t r) : Fits t r (round₂ t r) := by
  have hu : S₂ t r ≤ H₂ t r := by rw [← S₂_score]; exact (best_score ..).1
  have hv := h.ratio_I ht (by linarith only [h₁,hu,h.upper₂])
  have hc := h.cmin
  have hm := recombine t r
  rcases even_or_odd t r with he|he
  · have h₀ : 96 ≤ M t r := by omega
    have hh : (3*M t r-16*Jₛ t r)^2 ≤ 2*M t r+71 := by
      rw [S₂_eq,secondScore,if_neg (by omega)] at h₃
      linarith only [even_loss he,h₃]
    have hx : (2*(3*M t r-16*Jₛ t r))^2 ≤ (M t r)^2 := by
      linarith only [hh,h₀,sq_nonneg (M t r-96)]
    rw [sq_le_sq,abs_of_nonneg (by omega : 0 ≤ M t r),abs_le] at hx
    rw [round₂,if_neg (by omega)]
    unfold Fits P₂; omega
  · rw [round₂,if_pos he]
    have ha := rounding t r
    unfold N at ha
    unfold Fits P₂; omega

theorem second_cover_I (h : Range t r) (hn : ¬oddEight t r)
    (h₁ : S₁ t r < S₂ t r) (h₃ : S₃ t r ≤ S₂ t r) :
    Covers t r (second t r (round₂ t r)) := by
  rcases lt_or_ge t 64 with ht|ht
  · rcases ((h.finite ht).2.resolve_left hn).1 h₁ h₃ with hf|⟨rfl,rfl⟩
    · exact fits_cover h hf
    · exact nine_9_8_5
  · exact fits_cover h (h.large_fit ht h₁.le h₃)

theorem attain_S₂ (h : Range t r) (hn : ¬oddEight t r)
    (h₁ : S₁ t r < S₂ t r) (h₃ : S₃ t r ≤ S₂ t r) :
    ∃ T, Standard T ∧ Covers t r T ∧ density T = 2/(S₂ t r:ℝ) := by
  have hp : 0 < S₂ t r := (lt_of_lt_of_le (by have := h.dpos; positivity) (safe₁ h.hr t)).trans h₁
  have he := (second_H t r (round₂ t r)).trans (S₂_score t r)
  rw [← he] at hp ⊢
  exact realizer (second_parity ..) hp (S₂_eligible t r) (second_cover_I h hn h₁ h₃)

end Broadcast.Grid.Index
