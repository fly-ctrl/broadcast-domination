import Broadcast.CornerConv
/-! The first, second and third units of unmet demand, including
the two portions of the cut that meet at a single corner. -/
namespace Broadcast.Quarter
open Finset Packed

def Residual (r : ℕ) := ∀ i, lane r i ≤ if i ∈ inner then 3 else 0
def remAt (a i : ℕ) := 3 - amountAt a i
def lack (a : ℕ) := deficit (signal a)

theorem calc_deficit (w : ℕ) (h : w ≤ 19) :
    ((35-w) &&& (3 * (((35-w) >>> 5) &&& 1))) = 3-w := by
  interval_cases w <;> decide

theorem lane_lack {a : ℕ} (ha : a ≼ₘ board) (i : ℕ) :
    lane (lack a) i = if i∈inner then remAt a i else 0 := by
  let w := 35*ones-signal a
  have hs (j : ℕ) : lane (signal a) j ≤ lane (35*ones) j := by
    rw [lane_signal ha,small_ones (by decide : 35<2048)]
    split
    · exact (amount_le ha ‹_›).trans (by decide)
    · exact le_rfl
  have hm (j : ℕ) : lane (35*ones-signal a) j =
      if j∈inner then 35-amountAt a j else 0 := by
    rw [lane_sub hs,lane_signal ha,small_ones (by decide : 35<2048)]
    split <;> rfl
  have hu (j : ℕ) : lane ones j<2^(11-5) := by rw [lane_ones];split <;> decide
  have ht (j : ℕ) : 3*lane ((w >>> 5) &&& ones) j<2048 := by
    have h := Nat.and_le_right (n:=lane (w >>> 5) j) (m:=lane ones j)
    rw [lane_and]
    have hv : lane ones j ≤ 1 := by rw [lane_ones];split <;> decide
    omega
  change lane (w &&& (3*((w >>> 5) &&& ones))) i = _
  rw [lane_and,lane_mul ht,lane_trim (by decide : 5≤11) hu,lane_ones]
  unfold w
  rw [hm]
  split
  · exact calc_deficit _ (amount_le ha ‹_›)
  · rfl

theorem lack_ok {a : ℕ} (ha : a ≼ₘ board) : Residual (lack a) := by
  intro i;rw [lane_lack ha];unfold remAt;split <;> omega

theorem Residual.le {r : ℕ} (hr : Residual r) (i : ℕ) : lane r i ≤ 3 := by
  have h := hr i;split at h <;> omega

theorem Residual.zero {r : ℕ} (hr : Residual r) {i : ℕ} (hi : i∉inner) : lane r i=0 :=
  Nat.eq_zero_of_le_zero (by simpa only [if_neg hi] using hr i)

theorem Residual.total {r : ℕ} (h : Residual r) :
    count r = ∑ i∈inner, lane r i := by
  apply lane_count (fun _ hi => h.zero hi)
  apply (sum_le_sum (s:=inner) (fun i _ => h.le i)).trans_lt
  simp [sizes.2]

theorem lack_total {a : ℕ} (ha : a ≼ₘ board) :
    count (lack a) = ∑ i∈inner, remAt a i := by
  rw [(lack_ok ha).total]
  exact sum_congr rfl (fun _ hi => (lane_lack ha _).trans (if_pos hi))

def unit1 (r : ℕ) := ((3*ones+r) >>> 2) &&& ones
def unit2 (r : ℕ) := (r >>> 1) &&& ones
def unit3 (r : ℕ) := unit2 r &&& r

theorem unit1_sub (r : ℕ) : unit1 r ≼ₘ board := (below_right _ _).trans ones_sub
theorem unit2_sub (r : ℕ) : unit2 r ≼ₘ board := (below_right _ _).trans ones_sub
theorem unit3_sub (r : ℕ) : unit3 r ≼ₘ board := (below_left _ r).trans (unit2_sub r)

variable {r : ℕ}
theorem lane_unit1 (hr : Residual r) (i : ℕ) : lane (unit1 r) i=if 1 ≤ lane r i then 1 else 0 := by
  have h (j : ℕ) : lane (3*ones) j+lane r j<2048 := by
    have := hr.le j
    rw [small_ones (by decide : 3<2048)]; split <;> omega
  rw [unit1,lane_trim (by decide : 2≤11)
    (by intro j;rw [lane_ones];split <;> decide),lane_add h,
    small_ones (by decide : 3<2048),lane_ones]
  by_cases hi : i ∈ inner
  · rw [if_pos hi,if_pos hi]
    have he := hr.le i
    interval_cases lane r i <;> decide
  · simp [hi,hr.zero hi]

theorem lane_unit2 (hr : Residual r) (i : ℕ) : lane (unit2 r) i=if 2 ≤ lane r i then 1 else 0 := by
  rw [unit2,lane_trim (by decide : 1≤11) (by intro j;rw [lane_ones];split <;> decide),lane_ones]
  by_cases hi : i∈inner
  · rw [if_pos hi]
    have := hr.le i
    interval_cases lane r i <;> decide
  · simp [hi,hr.zero hi]

theorem lane_unit3 (hr : Residual r) (i : ℕ) : lane (unit3 r) i=if 3 ≤ lane r i then 1 else 0 := by
  rw [unit3,lane_and,lane_unit2 hr]
  have := hr.le i
  interval_cases lane r i <;> decide

theorem unit_cells {u : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (hr : Residual r) (he : ∀ i, lane u i=if k ≤ lane r i then 1 else 0) :
    cells u=inner.filter (fun i => k ≤ lane r i) := by
  ext i
  rw [cells,mem_filter,mem_filter,he]
  by_cases hi : i∈inner
  · simp [hi,sub_field hi]
  · simp [hi,hr.zero hi,show ¬k ≤ 0 by omega]

theorem outer_eq : outer = col7+row7 := by decide +kernel
theorem lane_outer (i : ℕ) :
    lane outer i = lane col7 i + lane row7 i := by
  rw [outer_eq,lane_add]
  intro j;rw [lane_col7,lane_row7];split_ifs <;> decide
theorem outer_le (i : ℕ) : lane outer i ≤ 2 := by
  rw [lane_outer,lane_col7,lane_row7];split_ifs <;> decide

end Broadcast.Quarter
