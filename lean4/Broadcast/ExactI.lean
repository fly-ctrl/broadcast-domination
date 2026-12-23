import Broadcast.ThirdI
/-! Theorem I, including attainment, the exceptional case and arbitrary ties. -/
noncomputable section
namespace Broadcast.Grid
open Index
variable {t r : ℕ}

theorem Index.attain_I (h : Range t r) :
    ∃ T, Standard T ∧ Covers t r T ∧ density T = 2/(target t r:ℝ) := by
  by_cases hn : t=8 ∧ r=8
  · obtain ⟨rfl,rfl⟩ := hn
    rw [show target 8 8 = H 7 3 5 9 by decide +kernel]
    exact realizer ⟨by decide,by decide⟩ (by decide) (by decide) nine_8_7_5
  rw [target,if_neg hn]
  rcases le_or_gt (max (S₂ t r) (S₃ t r)) (S₁ t r) with hb|hb
  · rw [max_eq_left hb]; exact attain_S₁ h
  rw [max_eq_right hb.le]
  rcases le_or_gt (S₃ t r) (S₂ t r) with he|he
  · rw [max_eq_left he] at hb ⊢; exact attain_S₂ h hn hb he
  · rw [max_eq_right he.le] at hb ⊢; exact attain_S₃ h hn hb he

theorem exact_I (ht : 3 ≤ t) (hr : 2 ≤ r) (hrt : r ≤ t) :
    deltaStandard t r = 2/(target t r:ℝ) := by
  have h : Range t r := ⟨ht,hr,hrt⟩
  obtain ⟨T,hs,hc,he⟩ := attain_I h
  refine le_antisymm ((standard_le hs hc).trans he.le) (le_csInf ?_ ?_)
  · exact ⟨_,T,hs,hc,he⟩
  rintro _ ⟨U,hu,hv,rfl⟩
  exact necessary_I h hu hv

theorem ties_I (ht : 3 ≤ t) (hr : 2 ≤ r) (hrt : r ≤ t) (x j i : ℤ)
    (hx : Nearest (D t r-half r) 2 (half r) x)
    (hj : Nearest (3*M t r) 16 (M t r) j)
    (hi : Nearest (3*M t r+5) 16 1 i) :
    deltaStandard t r = if t=8 ∧ r=8 then 1/39 else
      2/((max (firstScore t r x) (max (secondScore t r j) (thirdScore t r i)) : ℤ):ℝ) := by
  rw [exact_I ht hr hrt, tie₁ hx, tie₂ hj, tie₃ hi,target]
  split <;> norm_num

end Broadcast.Grid
end
