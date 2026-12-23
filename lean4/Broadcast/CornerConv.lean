import Broadcast.QuarterField
/-! Verify the convolution stencils on single towers. Uniform
carry bounds justify their use on every subset. -/
namespace Broadcast.Quarter
open Finset Packed

def sig (i j : ℕ) := Grid.power 3 (point i) (point j)
def unitCost (j : ℕ) := lane fees j

theorem atom_mul (j k i : ℕ) :
    lane (atom j * k) i = if j ≤ i then lane k (i-j) else 0 := by
  by_cases h : j ≤ i
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [lane,atom,pow_add,← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel_left _ (show 0<2048^j by positivity),if_pos h,Nat.add_sub_cancel_left]
  · rw [if_neg h,lane,atom,← Nat.mod_mul_right_div_self]
    have hh : 2048^i * 2048 ∣ 2048^j * k := by
      rw [←pow_succ]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    rw [Nat.mod_eq_zero_of_dvd hh,Nat.zero_div]

def Short (k : ℕ) : Prop := ∀ i, lane k i ≤ 19
theorem short_of_check {k : ℕ} (h : k < 2048^97)
    (hv : ∀ i : Fin 97, lane k i.val ≤ 19) : Short k := by
  intro i
  by_cases hi : i<97
  · exact hv ⟨i,hi⟩
  rw [lane,Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp hi)))]
  decide

theorem shortP : Short kernelP := short_of_check (by decide +kernel) (by decide +kernel)
theorem shortR : Short revFees := short_of_check (by decide +kernel) (by decide +kernel)
theorem short1 : Short reach1 := short_of_check (by decide +kernel) (by decide +kernel)
theorem short2 : Short reach2 := short_of_check (by decide +kernel) (by decide +kernel)
theorem shortF : Short fees := short_of_check (by decide +kernel) (by decide +kernel)

theorem lane_conv_le {a k : ℕ} (_ha : a ≼ₘ board) (hk : Short k) (i : ℕ) :
    ∑ j ∈ cells a, lane (atom j*k) i ≤ 1539 := by
  apply (sum_le_sum (g:=fun _ => 19) (fun j _ => ?_)).trans
  · simp only [sum_const,smul_eq_mul];have := cells_card a;omega
  · rw [atom_mul];split;apply hk;decide

theorem lane_conv {a k : ℕ} (ha : a ≼ₘ board) (hk : Short k) (i : ℕ) :
    lane (a*k) i = ∑ j ∈ cells a, lane (atom j*k) i := by
  conv_lhs => rw [←encode_cells ha,selectCells,sum_mul]
  exact lane_total _ _ (fun j => (lane_conv_le ha hk j).trans_lt (by decide)) i

theorem conv_score : ∀ j∈field, lane (atom j * revFees) 96 = unitCost j := by decide +kernel

set_option exponentiation.threshold 2048 in
theorem score_eq {a : ℕ} (ha : a ≼ₘ board) : score a = ∑ j ∈ cells a, unitCost j := by
  have he : score a = lane (a*revFees) 96 := by
    change (((a*revFees) >>> (11*96)) &&& (2^11-1)) = _
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul,lane]
    rfl
  rw [he,lane_conv ha shortR]
  exact sum_congr rfl fun j hj => conv_score j (cells_sub _ hj)

set_option maxHeartbeats 8000000
set_option Elab.async false
theorem conv_signal : ∀ i ∈ inner, ∀ j ∈ field,
    lane (atom j * kernelP) (24+i) = sig i j := by decide +kernel

theorem stencil : ∀ j ∈ field, ∀ i ∈ inner,
    lane (atom i * reach2) (24+j) = (if 1 ≤ sig i j then 1 else 0) ∧
    lane (atom i * reach1) (24+j) = (if 2 ≤ sig i j then 1 else 0) ∧
    (3 ≤ sig i j ↔ i=j) ∧ sig i j ≤ 3 := by decide +kernel

theorem pay_min : ∀ j ∈ field, (∑ i ∈ inner, sig i j) ≤ unitCost j := by decide +kernel
theorem recv_max : ∀ i ∈ inner, (∑ j ∈ field, sig i j) ≤ 19 := by decide +kernel

theorem small_ones {k : ℕ} (h : k < 2048) (i : ℕ) :
    lane (k*ones) i = if i∈inner then k else 0 := by
  have hk (j : ℕ) : k*lane ones j < 2048 := by rw [lane_ones];split <;> simp [h]
  rw [lane_mul hk,lane_ones];split <;> simp
theorem small_board {k : ℕ} (h : k < 2048) (i : ℕ) :
    lane (k*board) i = if i∈field then k else 0 := by
  have hk (j : ℕ) : k*lane board j < 2048 := by rw [lane_board];split <;> simp [h]
  rw [lane_mul hk,lane_board];split <;> simp

def amountAt (a i : ℕ) := ∑ j ∈ cells a, sig i j

theorem amount_le {a i : ℕ} (_ha : a ≼ₘ board) (hi : i∈inner) :
    amountAt a i ≤ 19 := (sum_le_sum_of_subset (f:=sig i) (cells_sub a)).trans (recv_max i hi)

theorem lane_signal {a : ℕ} (ha : a ≼ₘ board) (i : ℕ) :
    lane (signal a) i = if i∈inner then amountAt a i else 0 := by
  change lane (((a*kernelP) >>> (11*24)) &&& (31*ones)) i = _
  rw [lane_and,lane_shift,small_ones (by decide : 31<2048)]
  by_cases hi : i∈inner
  · have he : lane (a*kernelP) (24+i) = amountAt a i :=
      (lane_conv ha shortP _).trans (sum_congr rfl fun j hj => conv_signal i hi j (cells_sub _ hj))
    rw [he,if_pos hi,if_pos hi,show (31:ℕ)=2^5-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt ((amount_le ha hi).trans_lt (by decide))
  · simp [hi]

end Broadcast.Quarter
