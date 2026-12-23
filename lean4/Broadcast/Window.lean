import Broadcast.Groups

/-! §§5–7. The window inequality with quantitative slack. A fixed
fraction of every overlap survives, as do all missing room allowances. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Long.Params
variable (a : Params)

def defect (S : Finset P) (f : Frame) :=
  (a.allowance + (if a.Strong S f then 2*a.r else 0)) - area (a.room f)

theorem regular_window {Z S : Finset P} {G : Finset Frame}
    (hS : ∀ q ∈ S, valid q) (h : a.Represents S G)
    (hc : area Z ≤ ∑ f ∈ G, area (a.room f)) :
    40 * (area Z + ∑ f ∈ G, a.defect S f) ≤
      40 * (G.card * a.allowance) + 19 * (∑ q ∈ a.clean S, a.loss S q) ∧
    0 ≤ ∑ f ∈ G, a.defect S f := by
  constructor
  · have hw := a.strong_cost h
    unfold defect
    rw [sum_sub_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const]
    simp only [nsmul_eq_mul]
    linarith only [hw,hc]
  · apply sum_nonneg
    intro f hf
    obtain ⟨p,hp⟩ := h f hf
    exact sub_nonneg.mpr (hp.room_cost hS)

theorem irregular_window {Z S : Finset P} (hv : ∀ p ∈ Z, valid p)
    (ho : ∀ p ∈ Z, a.Hole S p) (hi : ∀ p ∈ Z, ¬ a.Regular S p)
    (hc : ∀ p ∈ Z, a.Supply S p) :
    40 * area Z ≤ 19 * (∑ q ∈ a.bad S, a.loss S q) := by
  have hs : (Z.card:ℤ)*a.r ≤ ∑ q ∈ S, ∑ p ∈ Z, a.sig p q := by
    rw [sum_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum hc
  have hb : ((a.bad S).card:ℤ)*(5*a.D*a.r) ≤ ∑ q ∈ a.bad S, a.loss S q := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q hq => le_of_not_gt (mem_filter.mp hq).2
  have hr := a.hr
  have hd := a.hd
  have hh : 20*(3*a.D+132*a.r) ≤ 19*(5*a.D) := by omega
  have htop := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (sq_nonneg a.r))
    (Int.natCast_nonneg (a.bad S).card)
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℤ) ≤ 19))
  apply le_of_mul_le_mul_right _ (by omega : 0 < a.r)
  unfold area
  linarith only [hs, a.irregular_raw hv ho hi, htop]

theorem sharp {V S : Finset P} (hv : ∀ p ∈ V, valid p) (hS : ∀ q ∈ S, valid q)
    (ht : ∀ p ∈ V, a.Tested S p) :
    ∃ G, a.Represents S G ∧ G.card ≤ S.card ∧ 0 ≤ ∑ f ∈ G, a.defect S f ∧
    40 * (area V + ∑ f ∈ G, a.defect S f) + (∑ q ∈ S, a.loss S q) ≤
      40 * (S.card*(a.D^2+a.D%2) + G.card*a.allowance) := by
  let Z := a.holes V S
  let R := Z.filter (a.Regular S)
  let I := Z.filter (fun p => ¬ a.Regular S p)
  have hh : ∀ p ∈ Z, p ∈ V ∧ a.Hole S p := fun _ hp => a.mem_holes.mp hp
  have hv' : ∀ p ∈ Z, valid p := fun _ hp => hv _ (hh _ hp).1
  have ht' : ∀ p ∈ Z, a.Tested S p := fun _ hp => ht _ (hh _ hp).1
  obtain ⟨G,hG,hc⟩ := a.rooms (S := S) (Z := R) (by
    intro p hp
    obtain ⟨hz,hr⟩ := mem_filter.mp hp
    exact a.frame (hv' _ hz) (hh _ hz).2 (ht' _ hz) hr)
  obtain ⟨hr,hd⟩ := a.regular_window hS hG hc
  have hi := a.irregular_window (S := S) (Z := I)
    (fun _ hp => hv' _ (mem_filter.mp hp).1)
    (fun _ hp => (hh _ (mem_filter.mp hp).1).2)
    (fun _ hp => (mem_filter.mp hp).2)
    (fun p hp => ht' _ (mem_filter.mp hp).1 p (hv' _ (mem_filter.mp hp).1)
      (by have := a.hr; rw [close_iff]; omega))
  have hcard : area R + area I = area (a.holes V S) := by
    have h' : R.card+I.card = (a.holes V S).card := card_filter_add_card_filter_not _
    unfold area
    omega
  have hsum : (∑ q ∈ a.clean S, a.loss S q) + (∑ q ∈ a.bad S, a.loss S q) =
      ∑ q ∈ S, a.loss S q := sum_filter_add_sum_filter_not S (a.Good S) _
  refine ⟨G,hG,a.groups_le hG (false,false) S (by
    intro f hf p hp q hq _
    exact (hp.near hq).1),hd,?_⟩
  linarith only [hcard,hsum,hr,hi,a.union_bound V S hS]

theorem window_loss {V S : Finset P} (hv : ∀ p ∈ V, valid p) (hS : ∀ q ∈ S, valid q)
    (ht : ∀ p ∈ V, a.Tested S p) :
    40 * area V + (∑ q ∈ S, a.loss S q) ≤
      40 * (S.card*(a.D^2+(Grid.F a.r.toNat:ℤ))) := by
  obtain ⟨G,_,hg,hn,h⟩ := a.sharp hv hS ht
  have ha := mul_le_mul_of_nonneg_right (show (G.card:ℤ) ≤ S.card by omega) a.allowance_nn
  unfold allowance at ha h
  linarith only [h,hn,ha]

theorem window {V S : Finset P} (hv : ∀ p ∈ V, valid p) (hS : ∀ q ∈ S, valid q)
    (ht : ∀ p ∈ V, a.Tested S p) :
    area V ≤ S.card*(a.D^2+(Grid.F a.r.toNat:ℤ)) := by
  have := a.window_loss hv hS ht
  have : 0 ≤ ∑ q ∈ S, a.loss S q := sum_nonneg fun _ _ => a.loss_nn _ _
  omega

end Broadcast.Long.Params
end
