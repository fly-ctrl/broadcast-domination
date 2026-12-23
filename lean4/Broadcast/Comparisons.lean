import Broadcast.DemandOne
import Broadcast.StrictCap
import Broadcast.Exact4
import Broadcast.Comparison
import Broadcast.LongGrid
/-! The strict and equality comparisons of Section 4. -/
namespace Broadcast.Grid
variable {t r : ℕ}

theorem strict_long (hr : 2≤r) (hd : 80*r≤2*t-r) :
    delta (t+1) (r+2) < delta t r :=
  compared_if_sharp hr (by omega) (exact_A hr hd).ge

theorem strict_eventual (hr : 2≤r) :
    ∃ N : ℕ, ∀ t : ℕ, N≤t → delta (t+1) (r+2) < delta t r :=
  ⟨41*r,fun _ ht => strict_long hr (by omega)⟩

theorem never_eventual (hr : 2≤r) :
    ¬∃ N : ℕ, ∀ t : ℕ, N≤t → delta (t+1) (r+2) = delta t r := by
  rintro ⟨N,hN⟩
  obtain ⟨M,hM⟩ := strict_eventual hr
  exact (hM (M+N) (by omega)).ne (hN _ (by omega))

theorem for_three (ht : 4≤t) : delta (t+1) 5 < delta t 3 := by
  apply compared_if_sharp (by decide : 2≤3) ht
  rw [exact_three ht,show F 3=1 by decide]
  push_cast
  rw [show 2*(t:ℝ)^2-6*t+5=((2*t-3)^2+1)/2 by ring]
  rw [div_div_eq_mul_div,mul_comm];norm_num

theorem for_four (ht : 5≤t) : delta (t+1) 6 < delta t 4 := by
  apply compared_if_sharp (by decide : 2≤4) ht
  rw [exact_four (by omega),show F 4=4 by decide]
  push_cast
  rw [show 2*((t:ℝ)-2)^2+2=((2*t-4)^2+4)/2 by ring]
  rw [div_div_eq_mul_div,mul_comm];norm_num

theorem for_five (ht : 6≤t) : delta (t+1) 7 < delta t 5 := by
  refine (grid_A (by decide : 2≤7) (show 7≤t+1 by omega)).trans_lt
    (lt_of_eq_of_lt ?_ (strict_capped (by decide : 3≤5) (by omega : 5≤t)))
  rw [show F 7=9 by decide]
  push_cast;congr 1;ring

theorem strict_seven (hr : r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=8 ∨ r=10) (ht : r+1≤t) :
    delta (t+1) (r+2) < delta t r := by
  rcases hr with h|rfl|rfl|rfl|hh
  · exact four_families (.inl h) ht
  · exact for_three ht
  · exact for_four ht
  · exact for_five ht
  · exact four_families (.inr hh) ht

theorem one_three_eq (ht : 3≤t) : delta (t+1) 3 = delta t 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  rw [exact_three (by omega),exact_one]
  push_cast;congr 1;ring

theorem equality_boundary (ht : 2≤t) : delta (t+1) 3 = delta t 1 ↔ 3≤t := by
  refine ⟨fun he => ?_,one_three_eq⟩
  by_contra! hn
  obtain rfl : t=2 := by omega
  exact counterexample33.ne he

end Broadcast.Grid
