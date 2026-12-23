import Broadcast.Nine
import Broadcast.BranchG
/-! All nearest choices in the second branch, including ties and
the cases outside the continuous box. -/
noncomputable section
namespace Broadcast.Grid.Index
variable {t r : ℕ} {j : ℤ}

set_option synthInstance.maxSize 5000 in
set_option maxHeartbeats 2000000 in
theorem small_second : ∀ t r : Fin 16, ∀ j : Fin 6,
    3 ≤ t.val → 2 ≤ r.val → r.val ≤ t.val → C t.val r.val < 48 →
    H₁ t.val r.val ≤ H₂ t.val r.val → Near t.val r.val (j.val:ℤ) →
    ¬Fits t.val r.val (j.val:ℤ) → t.val=r.val ∧
      ((t.val=3 ∧ j.val=1) ∨ (t.val=5 ∧ j.val=2) ∨ (t.val=6 ∧ j.val=2) ∨
       (t.val=7 ∧ j.val=2) ∨ (t.val=9 ∧ j.val=3)) := by decide +kernel

theorem cover₂ (h : Range t r) (hg : H₁ t r ≤ H₂ t r) (hj : Near t r j) :
    Covers t r (second t r j) := by
  by_cases hh : Fits t r j
  · exact fits_cover h hh
  have hc : C t r < 48 := lt_of_not_ge fun hl => hh (near_fits h hg hl hj)
  have := h.cmin
  have := h.cpos
  have := h.ht
  have hu : 0 ≤ j ∧ j < 6 := by unfold Near N M e at hj; omega
  have hl : (j.toNat:ℤ) = j := Int.toNat_of_nonneg hu.1
  obtain ⟨he,ha⟩ := small_second ⟨t,by omega⟩ ⟨r,by omega⟩ ⟨j.toNat,by omega⟩
    h.lower h.hr h.ht hc hg (by simpa only [hl] using hj) (by simpa only [hl] using hh)
  change t=r at he
  subst r
  simp only at ha
  rcases ha with ⟨rfl,he'⟩|⟨rfl,he'⟩|⟨rfl,he'⟩|⟨rfl,he'⟩|⟨rfl,he'⟩ <;> rw [← hl,he']
  · exact nine_3_3_1
  · exact nine_5_4_3
  · exact nine_6_5_4
  · exact nine_7_7_3
  · exact nine_9_8_5

theorem attain₂ (h : Range t r) (hg : H₁ t r ≤ H₂ t r) (hj : Near t r j) :
    Single (second t r j) ∧ Covers t r (second t r j) ∧
    density (second t r j) = 2/(H₂ t r:ℝ) := by
  have hh := (second_H t r j).trans ((best_score t r j).2.mpr hj)
  have hu : 0 < H (P₂ t r j) (Q₂ t r j) (Z₂ t r j) (W₂ t r j) := by
    rw [hh,← max_eq_right hg]; exact h.positive
  have hp := second_parity t r j
  exact ⟨hp.single hu.ne',cover₂ h hg hj,by rw [second,hp.density_eq hu,hh]⟩

theorem attain (h : Range t r) :
    ∃ T, Single T ∧ Covers t r T ∧ density T = 2/(best t r:ℝ) := by
  unfold best
  rcases le_total (H₁ t r) (H₂ t r) with ha|ha
  · rw [max_eq_right ha]; exact ⟨_,attain₂ h ha (near_d t r)⟩
  · rw [max_eq_left ha]; exact attain₁ h

theorem grid_lat_le {T : Set Pt} (h : Single T) (hc : Covers t r T) : deltaLat t r ≤ density T := by
  apply csInf_le _ (show density T ∈ {d | ∃ U, Single U ∧ Covers t r U ∧ density U = d} from ⟨T,h,hc,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨T,_,_,rfl⟩
  exact density_nonneg _

theorem upper_G (h : Range t r) : deltaLat t r ≤ 2/(best t r:ℝ) := by
  obtain ⟨T,hs,hc,he⟩ := attain h
  exact (grid_lat_le hs hc).trans_eq he

end Broadcast.Grid.Index
end
