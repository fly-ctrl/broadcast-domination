import Broadcast.Deficits
/-! Incremental cost: each remaining tower may save at most the
current unmet units at the receivers in its radius-two diamond. -/
namespace Broadcast.Quarter
open Finset Packed

def gain (r j : ℕ) := ∑ i ∈ inner, min (lane r i) (sig i j)

theorem gain_bound {j : ℕ} (r : ℕ) (hj : j∈field) : gain r j ≤ unitCost j :=
  (sum_le_sum (s:=inner) fun i _ => min_le_right (lane r i) (sig i j)).trans (pay_min j hj)

theorem stencil_small (i : ℕ) : lane reach1 i ≤ 1 ∧ lane reach2 i ≤ 1 := by
  by_cases h : i < 49
  · have h : ∀ i : Fin 49, lane reach1 i.val ≤ 1 ∧ lane reach2 i.val ≤ 1 := by decide +kernel
    exact h ⟨i,‹i<49›⟩
  have hh : 2048^49 ≤ 2048^i := Nat.pow_le_pow_right (by decide) (by omega)
  unfold lane
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le (by decide +kernel : reach1<2048^49) hh),
      Nat.div_eq_of_lt (lt_of_lt_of_le (by decide +kernel : reach2<2048^49) hh)]
  decide

theorem unit_conv {a k : ℕ} (ha : a ≼ₘ board) (hk : ∀ i, lane k i ≤ 1) (i : ℕ) :
    lane (a*k) i ≤ 81 := by
  rw [lane_conv ha (fun i => (hk i).trans (by decide)) i]
  apply (sum_le_sum (g:=fun _ => 1) (fun j _ => ?_)).trans
  · simpa using cells_card a
  · rw [atom_mul];split;apply hk;decide

def both (r : ℕ) := unit1 r * reach2 + unit2 r * reach1

theorem lane_both (r i : ℕ) :
    lane (both r) i = lane (unit1 r*reach2) i + lane (unit2 r*reach1) i := by
  apply lane_add
  intro j
  have h := unit_conv (unit1_sub r) (fun i => (stencil_small i).2) j
  have g := unit_conv (unit2_sub r) (fun i => (stencil_small i).1) j
  omega

theorem first_gains {r j : ℕ} (hr : Residual r) (hj : j∈field) :
    lane (unit1 r*reach2) (24+j) =
      ∑ i ∈ inner, if 1 ≤ lane r i ∧ 1 ≤ sig i j then 1 else 0 := by
  rw [lane_conv (unit1_sub r) short2,unit_cells 1 le_rfl hr (lane_unit1 hr),
    sum_filter]
  apply sum_congr rfl
  intro i hi
  rw [(stencil j hj i hi).1]
  split_ifs <;> omega

theorem second_gains {r j : ℕ} (hr : Residual r) (hj : j∈field) :
    lane (unit2 r*reach1) (24+j) =
      ∑ i ∈ inner, if 2 ≤ lane r i ∧ 2 ≤ sig i j then 1 else 0 := by
  rw [lane_conv (unit2_sub r) short1,unit_cells 2 (by decide) hr (lane_unit2 hr),
    sum_filter]
  apply sum_congr rfl
  intro i hi
  rw [(stencil j hj i hi).2.1]
  split_ifs <;> omega

theorem third_gains {r j : ℕ} (hr : Residual r) (hj : j∈field) :
    lane (unit3 r) j = ∑ i ∈ inner, if 3 ≤ lane r i ∧ 3 ≤ sig i j then 1 else 0 := by
  rw [lane_unit3 hr,sum_eq_single j]
  · by_cases h : j∈inner
    · simp [(stencil j hj j h).2.2.1]
    · simp [hr.zero h]
  · intro i hi hne;simp [(stencil j hj i hi).2.2.1,hne]
  · intro h;simp [hr.zero h]

theorem combine_gain {r j : ℕ} (hr : Residual r) (hj : j∈field) :
    lane (both r) (24+j) + lane (unit3 r) j = gain r j := by
  rw [lane_both,first_gains hr hj,second_gains hr hj,third_gains hr hj,
    ←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have he := hr.le i
  have hu := (stencil j hj i hi).2.2.2
  interval_cases lane r i <;> interval_cases sig i j <;> decide

theorem lane_useful {r : ℕ} (hr : Residual r) (j : ℕ) :
    lane (useful r) j = if j∈field then gain r j else 0 := by
  let core := ((both r) >>> (11*24)) &&& (31*board)
  have hc (i : ℕ) : lane core i=if i∈field then lane (both r) (24+i) else 0 := by
    simp only [core,lane_and,lane_shift,small_board (by decide : 31<2048)]
    by_cases hi : i∈field
    · rw [if_pos hi,if_pos hi,show (31:ℕ)=2^5-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
      have hf : unitCost i ≤ 19 := shortF i
      have hm := combine_gain hr hi
      exact Nat.mod_eq_of_lt (by have := gain_bound r hi;norm_num;omega)
    · simp [hi]
  have hu (i : ℕ) : lane core i+lane (unit3 r) i = if i∈field then gain r i else 0 := by
    rw [hc]
    by_cases hi : i∈field
    · rw [if_pos hi,if_pos hi];exact combine_gain hr hi
    · rw [if_neg hi,if_neg hi,lane_unit3 hr,hr.zero (fun h => hi (sub_field h))]
      rfl
  change lane (core+unit3 r) j = _
  rw [lane_add _ _,hu]
  intro i
  rw [hu]
  split
  · exact (gain_bound r ‹_›).trans_lt (lane_lt _ _)
  · decide

theorem lane_allowed {r : ℕ} (hr : Residual r) {k : ℕ} (hk : k ≤ 511)
    {j : ℕ} (hj : j∈field) :
    lane (allowed k r) j = if unitCost j ≤ k+gain r j then 1 else 0 := by
  let sum := (512+k)*board + useful r
  have he (i : ℕ) :
      lane sum i = if i∈field then 512+k+gain r i else 0 := by
    have hc : 512+k<2048 := by omega
    have hh (j : ℕ) : lane ((512+k)*board) j + lane (useful r) j < 2048 := by
      rw [small_board hc,lane_useful hr]
      split
      · have hs : unitCost j ≤ 19 := shortF j
        have := gain_bound r ‹_›;omega
      · decide
    rw [lane_add hh,small_board hc,lane_useful hr]
    split <;> rfl
  have hs (i : ℕ) : lane fees i ≤ lane sum i := by
    rw [he]
    split
    · have := shortF i;omega
    · have hb : fees = (fees &&& (31*board)) := by decide +kernel
      conv_lhs => rw [hb,lane_and,small_board (by decide : 31 < 2048),if_neg ‹_›]
      simp
  change lane (((sum-fees) >>> 9) &&& board) j = _
  rw [lane_trim (by decide : 9 ≤ 11) (by intro i;rw [lane_board];split <;> decide),
    lane_sub hs,he,lane_board,if_pos hj,if_pos hj,Nat.shiftRight_eq_div_pow,
    show (1:ℕ)=2^1-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
  have := gain_bound r hj
  have hf : unitCost j ≤ 19 := shortF j
  change (512+k+gain r j-unitCost j)/512%2 = _
  split <;> omega

end Broadcast.Quarter
