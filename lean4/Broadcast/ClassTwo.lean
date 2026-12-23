import Broadcast.Diagonal
/-! Strength two, both directions including periodicity. -/
namespace Broadcast.Grid

theorem regular_X {T : Set Pt} (m : ℤ) (hm : 0 < m)
    (hx : ∀ x y, X T (x+m) y = X T x y)
    (hy : ∀ x y, X T x (y+m) = X T x y) : DoublyPeriodic T := by
  have he (x y : ℤ) : (x,y) ∈ T ↔ X T x y = 1 := by simp [X]
  refine ⟨(m,0),(0,m),by simp [det,hm.ne'],?_,?_⟩
  · rintro ⟨x,y⟩
    simp only [Prod.mk_add_mk,add_zero,he,hx]
  · rintro ⟨x,y⟩
    simp only [Prod.mk_add_mk,add_zero,he,hy]

/-- Eight axis bands. The phase is subtracted in x-2y modulo 4,
or in its transposed version. -/
theorem classify23 (T : Set Pt) :
    (DoublyPeriodic T ∧ Covers 2 3 T ∧ density T = delta 2 3) ↔
    ∃ s : Fin 4, X T = Rule.band s.val ∨ X T = flip (Rule.band s.val) := by
  have he : delta 2 3 = (↑(3:ℕ):ℝ)/6 := by rw [exact23]; norm_num
  rw [← Rule.band_iff]
  constructor
  · rintro ⟨hp,h⟩; exact (optimum_two he hp).mp h
  · intro h
    have hp : DoublyPeriodic T := by
      obtain ⟨s,hs|hs⟩ := Rule.band_iff.mp h
      all_goals
        apply regular_X 4 (by decide)
        all_goals intro x y; rw [hs]; simp only [flip,Rule.band]; split_ifs <;> omega
    exact ⟨hp,(optimum_two he hp).mpr h⟩

/-- Six diagonal hole patterns. The missing class is x-y=s or
x+y=s modulo 3. -/
theorem classify24 (T : Set Pt) :
    (DoublyPeriodic T ∧ Covers 2 4 T ∧ density T = delta 2 4) ↔
    ∃ (s : Fin 3) (b : Bool), X T = Rule.diag s.val b := by
  have he : delta 2 4 = (↑(4:ℕ):ℝ)/6 := by rw [exact24]; norm_num
  rw [← Rule.diag_iff]
  constructor
  · rintro ⟨hp,h⟩; exact (optimum_two he hp).mp h
  · intro h
    have hp : DoublyPeriodic T := by
      obtain ⟨s,b,hs⟩ := Rule.diag_iff.mp h
      apply regular_X 3 (by decide)
      all_goals intro x y; rw [hs]; cases b <;> simp [Rule.diag] <;> split_ifs <;> omega
    exact ⟨hp,(optimum_two he hp).mpr h⟩

end Broadcast.Grid
