import Broadcast.LongGrid
/-! A finite-window argument for a prescribed subset and corner.
Missing rooms and rooms with large defect are both charged. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Long.Params
variable {a : Params} {S V Z : Finset P} {ε : ℝ}

def slack (a : Params) (V S : Finset P) : ℤ :=
  40*(S.card*(a.D^2+(Grid.F a.r.toNat:ℤ))-area V)

structure SmallSlack (a : Params) (V S Z : Finset P) (ε : ℝ) : Prop where
  valid_v : ∀ p ∈ V, valid p
  valid_s : ∀ p ∈ S, valid p
  tested : ∀ p ∈ V, a.Tested S p
  sub : Z ⊆ S
  small : (a.slack V S : ℝ) < Z.card*ε

namespace SmallSlack
variable (h : a.SmallSlack V S Z ε)
include h

theorem sparse : ∃ q ∈ Z, (a.loss S q : ℝ) < ε := by
  by_contra! hm
  have hb : ∑ q ∈ Z, a.loss S q ≤ a.slack V S := by
    refine (sum_le_sum_of_subset_of_nonneg h.sub (fun _ _ _ => a.loss_nn S _)).trans ?_
    unfold slack
    linarith only [a.window_loss h.valid_v h.valid_s h.tested]
  have hn := (Int.cast_le (R:=ℝ)).mpr hb
  rw [Int.cast_sum] at hn
  apply h.small.not_ge
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum hm).trans hn

theorem corner (c : Corner) (hε : ε ≤ (a.allowance:ℝ)) :
    ∃ q ∈ Z, ∃ f p, a.At S p f ∧ q ∈ f.pts ∧ sector p q = c ∧ (a.defect S f:ℝ) < ε := by
  obtain ⟨G,hG,hg,hn,hs⟩ := a.sharp h.valid_v h.valid_s h.tested
  have hb : ((S.card:ℤ)-G.card)*a.allowance + ∑ f ∈ G, a.defect S f ≤ a.slack V S := by
    have hp := mul_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr hg)) a.allowance_nn
    have hl : 0 ≤ ∑ q ∈ S, a.loss S q := sum_nonneg fun _ _ => a.loss_nn S _
    unfold slack
    unfold allowance at *
    linarith only [hp,hn,hs,hl]
  by_contra! hm
  let A := G.filter fun f => (a.defect S f:ℝ) < ε
  let B := G.filter fun f => ¬(a.defect S f:ℝ) < ε
  have ha : A.card ≤ (S \ Z).card := by
    apply a.groups_le (G:=A) (fun f hf => hG f (mem_filter.mp hf).1) c
    intro f hf p hp q hq he
    exact mem_sdiff.mpr ⟨(hp.near hq).1,fun hz => ((mem_filter.mp hf).2).not_ge (hm q hz f p hp hq he)⟩
  have hc : B.card * ε ≤ (↑(∑ f ∈ G, a.defect S f):ℝ) := by
    rw [← nsmul_eq_mul,← sum_const,Int.cast_sum]
    refine le_trans (sum_le_sum (s:=B) (g:=fun f => (a.defect S f:ℝ)) ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
    · intro f hf; exact le_of_not_gt (mem_filter.mp hf).2
    · intro f hf _
      obtain ⟨p,hp⟩ := hG f hf
      exact Int.cast_nonneg (sub_nonneg.mpr (hp.room_cost h.valid_s))
  have hd : A.card + B.card = G.card := card_filter_add_card_filter_not _
  have hi := card_sdiff_add_card_eq_card h.sub
  have hr : (S.card:ℝ) - G.card ≥ 0 := sub_nonneg.mpr (by exact_mod_cast hg)
  have hh : 0 ≤ ε := by
    by_contra! hneg
    have hx := mul_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr hg)) a.allowance_nn
    have hx' := Int.cast_nonneg (R:=ℝ) ((add_nonneg hx hn).trans hb)
    exact (hx'.trans_lt h.small).not_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg.le)
  have he : (Z.card:ℝ) ≤ (S.card:ℝ) - G.card + B.card := by
    have hv : Z.card + G.card ≤ S.card + B.card := by omega
    linarith only [show (Z.card:ℝ)+G.card ≤ S.card+B.card by exact_mod_cast hv]
  have hu := (Int.cast_le (R:=ℝ)).mpr hb
  rw [Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at hu
  apply h.small.not_ge
  exact (mul_le_mul_of_nonneg_right he hh).trans (by
    rw [add_mul]; exact (add_le_add (mul_le_mul_of_nonneg_left hε hr) hc).trans hu)

end SmallSlack
end Broadcast.Long.Params
end
