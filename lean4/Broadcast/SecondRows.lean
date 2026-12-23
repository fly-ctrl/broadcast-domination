import Broadcast.Settlement
/-! Second exterior towers can each contribute at just one receiver.
The two sets of receivers meet at cell 84. In the ambiguous one-unit
case allocate that unit to x whenever x actually contains the bit. -/
namespace Broadcast.Quarter
open Finset Packed

def minimumX (r : ℕ) := ((3*ones+r) >>> 2) &&& col7
def minimumY (r : ℕ) := ((3*ones+r) >>> 2) &&& row7

theorem sub_lanes {s t : ℕ} (hs : s ≼ₘ board) (ht : t ≼ₘ board)
    (hle : ∀ i, lane s i ≤ lane t i) : s ≼ₘ t := by
  have he : cells s ⊆ cells t := by
    intro i hi
    have h := hle i
    rw [cell_lane hs,cell_lane ht,if_pos hi] at h
    by_contra hn;rw [if_neg hn] at h;omega
  simpa only [encode_cells hs,encode_cells ht] using select_sub he

theorem center_lane (i : ℕ) : lane center i=if 84=i then 1 else 0 := by
  rw [edges_eq.2.2.2,lane_atom]

theorem erase_center {m : ℕ} (hm : m ≼ₘ board) (hc : lane m 84=1) :
    (m-center) ≼ₘ board ∧
    ∀ i, lane (m-center) i = if i=84 then 0 else lane m i := by
  have he (i : ℕ) : lane center i ≤ lane m i := by
    rw [center_lane]
    split
    · subst i;omega
    · exact Nat.zero_le _
  have h₁ (i : ℕ) : lane (m-center) i = if i=84 then 0 else lane m i := by
    rw [lane_sub he,center_lane]
    split_ifs <;> first | omega | subst i;omega
  have hs : (m-center) &&& m=m-center := by
    apply lane_ext
    intro i
    rw [lane_and,h₁]
    split <;> simp
  exact ⟨(sub_iff.mpr hs).trans hm,h₁⟩

theorem lane_minX {r : ℕ} (hr : Residual r) (i : ℕ) :
    lane (minimumX r) i = if 1 ≤ lane r i then lane col7 i else 0 := by
  have he : minimumX r=unit1 r &&& col7 := by
    rw [minimumX,unit1,Nat.and_assoc,Nat.and_comm ones,sub_iff.mp col_sub]
  rw [he,lane_and,lane_unit1 hr,lane_col7]
  split_ifs <;> rfl
theorem lane_minY {r : ℕ} (hr : Residual r) (i : ℕ) :
    lane (minimumY r) i = if 1 ≤ lane r i then lane row7 i else 0 := by
  have he : minimumY r=unit1 r &&& row7 := by
    rw [minimumY,unit1,Nat.and_assoc,Nat.and_comm ones,sub_iff.mp row_sub]
  rw [he,lane_and,lane_unit1 hr,lane_row7]
  split_ifs <;> rfl

theorem minX_sub (r : ℕ) : minimumX r ≼ₘ board :=
  (below_right _ _).trans (col_sub.trans ones_sub)
theorem minY_sub (r : ℕ) : minimumY r ≼ₘ board :=
  (below_right _ _).trans (row_sub.trans ones_sub)

theorem under_center {r : ℕ} (hr : Residual r) :
    (r &&& (3*center) = center) ↔ lane r 84=1 := by
  have hm (i : ℕ) : lane (r &&& (3*center)) i=if 84=i then lane r i else 0 := by
    rw [lane_and,edges_eq.2.2.2,lane_single (by decide : 3 < 2048)]
    by_cases h : 84=i
    · rw [if_pos h,if_pos h,show (3:ℕ)=2^2-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by have := hr.le i;norm_num;omega)
    · simp [h]
  constructor
  · intro he
    have hu := hm 84
    rw [he,center_lane,if_pos rfl,if_pos rfl] at hu
    exact hu.symm
  · intro he;apply lane_ext;intro i
    rw [hm,center_lane]
    split;subst i;exact he;rfl

variable {a x y : ℕ}
theorem min_prior (h : Admissible a x y) (i : ℕ) (hne : i≠84 ∨ lane (lack a) 84 ≠ 1) :
    lane (minimumX (lack a)) i ≤ lane x i ∧ lane (minimumY (lack a)) i ≤ lane y i := by
  rw [lane_minX (lack_ok h.1),lane_minY (lack_ok h.1)]
  split_ifs with ht
  · have hi : i∈inner := by
      by_contra hh;rw [(lack_ok h.1).zero hh] at ht;omega
    have hr : lane (lack a) i ≤ lane x i+lane y i := by
      rw [lane_lack h.1,if_pos hi,remAt]
      have := h.2.2.2 i hi;omega
    have hx := (lane_below h.2.1 i).le
    have hy := (lane_below h.2.2.1 i).le
    have hn : i≠84 ∨ lane (lack a) i ≠ 1 := by
      rcases hne with he|he
      · exact .inl he
      by_cases he' : i=84;subst i;exact .inr he;exact .inl he'
    rw [lane_row7] at hy ⊢
    rw [lane_col7] at hx ⊢
    split_ifs at * <;> omega
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem complete_ok (h : Violation a x y) (hc : completeAt a (lack a) = true) : False := by
  let r := lack a
  have hr := lack_ok h.ok.1
  have hx := h.ok.2.1.trans (col_sub.trans ones_sub)
  have hy := h.ok.2.2.1.trans (row_sub.trans ones_sub)
  change (bif Nat.beq (r &&& (3*center)) center then
    settleAt a (score a) (minimumX r) (minimumY r-center) false &&
    settleAt a (score a) (minimumX r-center) (minimumY r) true
    else settleAt a (score a) (minimumX r) (minimumY r) false) = true at hc
  cases he : Nat.beq (r &&& (3*center)) center
  · rw [he,Bool.cond_false] at hc
    have hn : lane r 84≠1 := by
      intro h1
      have hb := (under_center hr).mpr h1
      have : Nat.beq (r &&& (3*center)) center=true := by rw [Nat.beq_eq];exact hb
      exact Bool.noConfusion (he.symm.trans this)
    exact paid_excludes h
      (sub_lanes (minX_sub _) hx fun i => (min_prior h.ok i (.inr hn)).1)
      (sub_lanes (minY_sub _) hy fun i => (min_prior h.ok i (.inr hn)).2) (by simp) hc
  · rw [he,Bool.cond_true,Bool.and_eq_true] at hc
    rw [Nat.beq_eq,under_center hr] at he
    have h1 : lane (minimumX r) 84=1 := by rw [lane_minX hr,he];decide +kernel
    have h2 : lane (minimumY r) 84=1 := by rw [lane_minY hr,he];decide +kernel
    by_cases hp : lane x 84=1
    · obtain ⟨h₁,h₂⟩ := erase_center (minY_sub _) h2
      refine paid_excludes h (sub_lanes (minX_sub _) hx ?_) (sub_lanes h₁ hy ?_) (by simp) hc.1
      · intro i
        by_cases hi : i=84
        · subst i;rw [hp,h1]
        · exact (min_prior h.ok _ (.inl hi)).1
      · intro i;rw [h₂];split
        · exact Nat.zero_le _
        · exact (min_prior h.ok _ (.inl ‹_›)).2
    · obtain ⟨h₁,h₂⟩ := erase_center (minX_sub _) h1
      refine paid_excludes h (sub_lanes h₁ hx ?_) (sub_lanes (minY_sub _) hy ?_) ?_ hc.2
      · intro i;rw [h₂];split
        · exact Nat.zero_le _
        · exact (min_prior h.ok _ (.inl ‹_›)).1
      · intro i
        by_cases hi : i=84
        · subst i
          rw [h2]
          have hs := h.ok.2.2.2 84 (by decide +kernel)
          have := cell_binary hx 84
          rw [lane_lack h.ok.1,if_pos (by decide +kernel : 84∈inner),remAt] at he
          omega
        · exact (min_prior h.ok _ (.inl hi)).2
      · intro _
        rw [edges_eq.2.2.2,has_atom,Bool.eq_false_iff]
        exact fun ht => hp ((binary_bit (board_eq ▸ hx : x ≼ₘ selectCells field) 84).mp ht)

end Broadcast.Quarter
