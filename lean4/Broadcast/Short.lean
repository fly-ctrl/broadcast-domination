import Broadcast.Square
import Broadcast.Mass
import Broadcast.Examples

namespace Broadcast

namespace Board
noncomputable def gamma (t r m n : ℕ) :=
  sInf {k : ℕ | ∃ s : List (Site m n), Valid t r s ∧ s.length = k}

theorem square16 : gamma 3 3 16 16 ≤ 53 ∧ 53 < old 16 16 ∧ old 16 16 = 60 :=
  ⟨Nat.sInf_le (show 53 ∈ {k | ∃ s : List (Site 16 16), Valid 3 3 s ∧ s.length = k}
    from ⟨towers, witness.2, witness.1⟩), by decide, by decide⟩

theorem false_formula :
    ¬ ∀ m n : ℕ, 16 ≤ m → m ≤ n → gamma 3 3 m n = old m n :=
  fun h => (lt_of_le_of_lt square16.1 square16.2.1).ne (h 16 16 le_rfl le_rfl)
end Board

namespace Grid

theorem raw_formula (t : ℕ) : (mass t t : ℝ) = t * (2 * (t:ℝ)^2 + 1) / 3 := by
  rw [mass_formula le_rfl]
  ring

theorem raw_lower {t r : ℕ} {T : Set Pt} (hT : Covers t r T) :
    (r:ℝ) / (t * (2 * (t:ℝ)^2 + 1) / 3) ≤ delta t r := by
  apply le_delta hT
  intro S hS
  rw [← raw_formula]
  exact counting hS le_rfl (Or.inr le_rfl)

theorem exact23 : delta 2 3 = 1/2 := by
  refine le_antisymm ((delta_le mod4.1).trans_eq mod4.2) ?_
  have h := raw_lower mod4.1
  norm_num at h ⊢
  exact h

theorem exact24 : delta 2 4 = 2/3 := by
  refine le_antisymm ((delta_le mod3.1).trans_eq mod3.2) ?_
  have h := raw_lower mod3.1
  norm_num at h ⊢
  exact h

theorem exact21 : delta 2 1 = 1/5 := by
  refine le_antisymm ((delta_le mod5.1).trans_eq mod5.2) ?_
  have h := capped_lower (t := 2) (r := 1) (by decide) (by decide)
  norm_num at h ⊢
  exact h

/-- The equality in Drews–Harris–Randolph Conjecture 2 fails at its start. -/
theorem counterexample33 : delta 3 3 < delta 2 1 := by
  rw [exact21]
  exact upper33.trans_lt (by norm_num)

end Grid
end Broadcast
