import Broadcast.GridGap

/-! §4. Strict comparisons on the unrestricted grid, with no matching
lower bound at the new parameter required. -/
namespace Broadcast.Grid

theorem compared {t r : ℕ} (hr : 2 ≤ r) (ht : r+1 ≤ t) {c : ℝ}
    (hl : 2/((2*(t:ℝ)-r)^2 + c) ≤ delta t r)
    (hc : 0 ≤ c) (hf : c < F (r+2)) :
    delta (t+1) (r+2) < delta t r := by
  have hD : 0 < 2*(t:ℝ)-r := by exact sub_pos.mpr (by exact_mod_cast (by omega : r < 2*t))
  refine (grid_A (show 2 ≤ r+2 by omega) (show r+2 ≤ t+1 by omega)).trans_lt (lt_of_lt_of_le ?_ hl)
  rw [show 2*((t+1:ℕ):ℝ)-((r+2:ℕ):ℝ) = 2*t-r by push_cast; ring]
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)

theorem compared_capped {t r : ℕ} (hr : 2 ≤ r) (ht : r+1 ≤ t)
    (h : r^2+2 < 3*F (r+2)) : delta (t+1) (r+2) < delta t r := by
  refine compared hr ht (capped_lower (by omega : 0 < r) (by omega : r ≤ t))
    (by positivity) ?_
  rw [div_lt_iff₀ (by norm_num), mul_comm _ (3:ℝ)]
  exact_mod_cast h

theorem four_families {t r : ℕ} (hr : r = 2 ∨ r = 6 ∨ r = 8 ∨ r = 10) (ht : r+1 ≤ t) :
    delta (t+1) (r+2) < delta t r := by
  apply compared_capped (by omega) ht
  rcases hr with rfl|rfl|rfl|rfl <;> decide +kernel

theorem fixed_two {t : ℕ} (ht : 3 ≤ t) : delta (t+1) 4 < delta t 2 :=
  four_families (r := 2) (Or.inl rfl) ht

theorem no_eventual_equality :
    ¬ ∀ r : ℕ, 2 ≤ r → ∃ N : ℕ, ∀ t : ℕ, N ≤ t → delta (t+1) (r+2) = delta t r := by
  intro h
  obtain ⟨N,hN⟩ := h 2 le_rfl
  exact (fixed_two (t := N+3) (by omega)).ne (hN _ (by omega))

/-- This implication does not supply the long-range lower bound. -/
theorem compared_if_sharp {t r : ℕ} (hr : 2 ≤ r) (ht : r+1 ≤ t)
    (hl : 2/((2*(t:ℝ)-r)^2 + F r) ≤ delta t r) :
    delta (t+1) (r+2) < delta t r :=
  compared hr ht hl (by positivity) (by exact_mod_cast F_strict hr)

def proposed (r : ℕ) : ℕ :=
  match r with
  | 4 => 0
  | 5 => 3
  | 6 => 8
  | 7 => 5
  | 8 => 12
  | 9 => 15
  | 10 => 24
  | _ => 0

theorem seven_bounds {t r : ℕ} (hr : 4 ≤ r) (hh : r ≤ 10) (ht : r ≤ t) :
    delta t r ≤ 2/((2*(t:ℝ)-r)^2 + proposed r) ∧
    ((r = 4 ∨ r = 7 ∨ r = 8) → delta t r < 2/((2*(t:ℝ)-r)^2 + proposed r)) := by
  have hD : 0 < 2*(t:ℝ)-r := sub_pos.mpr (by exact_mod_cast (by omega : r < 2*t))
  have h := grid_A (by omega : 2 ≤ r) ht
  constructor
  · have hF : proposed r ≤ F r := by interval_cases r <;> decide
    refine h.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
    exact add_le_add_right (by exact_mod_cast hF) _
  · intro hj
    have hF : proposed r < F r := by rcases hj with rfl|rfl|rfl <;> decide
    refine h.trans_lt (div_lt_div_of_pos_left (by norm_num) (by positivity) ?_)
    exact add_lt_add_right (by exact_mod_cast hF) _

end Broadcast.Grid
