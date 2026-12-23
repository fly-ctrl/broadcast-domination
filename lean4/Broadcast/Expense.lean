import Broadcast.Useful
/-! Partial placements. Their fee plus the remaining demand
is monotone under extension, even though the interface price is not. -/
namespace Broadcast.Quarter
open Packed Finset

theorem cells_join {a b : ℕ} (ha : a ≼ₘ board) (hb : b ≼ₘ board) :
    cells (a ||| b) = cells a ∪ cells b := by
  ext i
  rw [cell_test (below_join ha hb),mem_union,cell_test ha,cell_test hb,
    Nat.testBit_or,Bool.or_eq_true]

theorem amount_mono {a b : ℕ} (hab : a ≼ₘ b) (hb : b ≼ₘ board) (i : ℕ) :
    amountAt a i ≤ amountAt b i := sum_le_sum_of_subset (cells_mono hab hb)

theorem amount_join {a b : ℕ} (ha : a ≼ₘ board) (hb : b ≼ₘ board) (i : ℕ) :
    amountAt (a ||| b) i ≤ amountAt a i+amountAt b i := by
  unfold amountAt
  rw [cells_join ha hb,←sum_union_inter]
  omega

def spent (a : ℕ) := expense a (lack a)
def Admissible (t x y : ℕ) := t ≼ₘ board ∧ x ≼ₘ col7 ∧ y ≼ₘ row7 ∧
  ∀ i∈inner, 3 ≤ amountAt t i + lane x i + lane y i

variable {t a b x y : ℕ}

theorem spent_mono (hat : a ≼ₘ t) (ht : t ≼ₘ board) : spent a ≤ spent t := by
  have ha := hat.trans ht
  have hs := cells_mono hat ht
  let V := cells t \ cells a
  have hu : score a + ∑ j∈V, unitCost j = score t := by
    rw [score_eq ha,score_eq ht,add_comm]; exact sum_sdiff hs
  have hl : count (lack a) ≤ count (lack t) + ∑ i∈inner, ∑ j∈V, sig i j := by
    rw [lack_total ha,lack_total ht,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    have he : amountAt a i + ∑ j∈V, sig i j = amountAt t i := by
      rw [add_comm];exact sum_sdiff hs
    unfold remAt; omega
  have hcost : (∑ i∈inner, ∑ j∈V, sig i j) ≤ ∑ j∈V, unitCost j := by
    rw [sum_comm]
    exact sum_le_sum (fun j hj => pay_min _ (cells_sub t (mem_sdiff.mp hj).1))
  change score a + count (lack a) ≤ score t + count (lack t)
  omega

theorem inner_total {m : ℕ} (hm : m ≼ₘ ones) : count m = ∑ i∈inner, lane m i := by
  have hv : Residual m := by
    intro i
    have := (lane_below hm i).le
    rw [lane_ones] at this
    split_ifs at * <;> omega
  exact hv.total

theorem spent_le (h : Admissible t x y) (hat : a ≼ₘ t) :
    spent a ≤ score t + count x + count y := by
  apply (spent_mono hat h.1).trans
  have hh : count (lack t) ≤ count x + count y := by
    rw [lack_total h.1,inner_total (h.2.1.trans col_sub),inner_total (h.2.2.1.trans row_sub),
      ← sum_add_distrib]
    exact sum_le_sum (fun i hi => by have := h.2.2.2 i hi;unfold remAt;omega)
  change score t+count (lack t) ≤ _
  omega

theorem spent_insert (ha : a ≼ₘ board) {j : ℕ} (hj : j∈field) (hn : j∉cells a) :
    spent (a ||| atom j) + gain (lack a) j = spent a + unitCost j := by
  have hb := below_join ha (mask_atom hj)
  have hc : cells (a ||| atom j)=insert j (cells a) := by
    rw [cells_join ha (mask_atom hj),cells_atom hj,union_comm,singleton_union]
  have hpay : score (a ||| atom j) = unitCost j + score a := by
    rw [score_eq hb,hc,sum_insert hn,score_eq ha]
  have hrem : count (lack (a ||| atom j))+gain (lack a) j = count (lack a) := by
    rw [lack_total ha,lack_total hb,gain,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have he : amountAt (a ||| atom j) i = sig i j + amountAt a i := by
      rw [amountAt,hc,sum_insert hn];rfl
    rw [lane_lack ha,if_pos hi]
    unfold remAt;omega
  change score (a ||| atom j) + count (lack (a ||| atom j)) + gain (lack a) j =
    score a + count (lack a) + unitCost j
  omega

theorem residual_join (h : Admissible t x y) (ht : t ≼ₘ a ||| b)
    (ha : a ≼ₘ board) (hb : b ≼ₘ board) (i : ℕ) (hi : i∈inner) :
    lane (lack a) i ≤ lane outer i + lane (signal b) i := by
  have hm := (amount_mono ht (below_join ha hb) i).trans (amount_join ha hb i)
  have hx := (lane_below h.2.1 i).le
  have hy := (lane_below h.2.2.1 i).le
  have := h.2.2.2 _ hi
  rw [lane_outer,lane_lack ha,lane_signal hb,if_pos hi,if_pos hi]
  unfold remAt;omega

end Broadcast.Quarter
