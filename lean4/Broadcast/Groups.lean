import Broadcast.Rooms
import Broadcast.Irregular

/-! §7. Bound the number of rooms by the number of towers. Even the
extra charges allow a factor of four, independent of the window. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Long.Params
variable (a : Params)

def Represents (S : Finset P) (G : Finset Frame) :=
  ∀ f ∈ G, ∃ p, a.At S p f

theorem rooms {Z S : Finset P} (h : ∀ p ∈ Z, ∃ f, a.At S p f) :
    ∃ G : Finset Frame, a.Represents S G ∧ area Z ≤ ∑ f ∈ G, area (a.room f) := by
  let F : P → Frame := fun p => if hp : p ∈ Z then (h p hp).choose else ⟨p,p,p,p⟩
  have hf : ∀ p ∈ Z, a.At S p (F p) := by
    intro p hp
    simpa only [F,dif_pos hp] using (h p hp).choose_spec
  refine ⟨Z.image F,?_,?_⟩
  · intro f hfg
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hfg
    exact ⟨p,hf p hp⟩
  · have hs : Z ⊆ (Z.image F).biUnion a.room :=
      fun p hp => mem_biUnion.mpr ⟨F p,mem_image_of_mem _ hp,(hf _ hp).contains⟩
    have hc := (card_le_card hs).trans card_biUnion_le
    unfold area
    rw [← mul_sum,← Nat.cast_sum]
    omega

theorem groups_le {S : Finset P} {G : Finset Frame} (h : a.Represents S G)
    (c : Corner) (T : Finset P)
    (ht : ∀ f ∈ G, ∀ p, a.At S p f → ∀ q ∈ f.pts, sector p q = c → q ∈ T) :
    G.card ≤ T.card := by
  have he : ∀ f ∈ G, ∃ q ∈ f.pts, q ∈ T ∧ ∃ p, a.At S p f ∧ sector p q = c := by
    intro f hf
    obtain ⟨p,hp⟩ := h f hf
    obtain ⟨q,hq,hs⟩ := hp.all_quadrants c
    exact ⟨q,hq,ht _ hf p hp _ hq hs,p,hp,hs⟩
  let Q (f : Frame) := if hf : f ∈ G then (he f hf).choose else f.w
  have hq : ∀ f ∈ G, Q f ∈ f.pts ∧ Q f ∈ T ∧ ∃ p, a.At S p f ∧ sector p (Q f) = c := by
    intro f hf
    simpa only [Q,dif_pos hf] using (he f hf).choose_spec
  refine card_le_card_of_injOn Q (fun f hf => (hq f hf).2.1) ?_
  intro f hf g hg heq
  obtain ⟨u,_,p,hp,hps⟩ := hq f hf
  obtain ⟨v,_,q,hg,hgs⟩ := hq g hg
  rw [← heq] at v hgs
  exact hp.determined hg u v (hps.trans hgs.symm)

theorem strong_le {S : Finset P} {G : Finset Frame} (h : a.Represents S G)
    (hs : ∀ f ∈ G, a.Strong S f) :
    G.card ≤ ((a.clean S).filter (a.Heavy S)).card * 4 := by
  let T := (a.clean S).filter (a.Heavy S)
  have he : ∀ f ∈ G, ∃ z : P × Corner, z.1 ∈ f.pts ∧ z.1 ∈ T ∧
      ∃ p, a.At S p f ∧ sector p z.1 = z.2 := by
    intro f hf
    obtain ⟨p,hp⟩ := h f hf
    obtain ⟨q,hq,ht⟩ := hs f hf
    exact ⟨(q,sector p q),hq,mem_filter.mpr ⟨mem_filter.mpr
      ⟨(hp.near hq).1,hp.good hq⟩,ht⟩,p,hp,rfl⟩
  let Q (f : Frame) := if hf : f ∈ G then (he f hf).choose else (f.w,(false,false))
  have hq : ∀ f ∈ G, (Q f).1 ∈ f.pts ∧ (Q f).1 ∈ T ∧
      ∃ p, a.At S p f ∧ sector p (Q f).1 = (Q f).2 := by
    intro f hf
    simpa only [Q,dif_pos hf] using (he f hf).choose_spec
  rw [show 4 = (univ : Finset Corner).card by decide,← card_product]
  refine card_le_card_of_injOn Q (fun f hf => mem_product.mpr ⟨(hq f hf).2.1,mem_univ _⟩) ?_
  intro f hf g hg heq
  obtain ⟨u,_,p,hp,hps⟩ := hq f hf
  obtain ⟨v,_,q,hg,hgs⟩ := hq g hg
  rw [← heq] at v hgs
  exact hp.determined hg u v (hps.trans hgs.symm)

theorem strong_cost {S : Finset P} {G : Finset Frame} (h : a.Represents S G) :
    80 * ((G.filter (a.Strong S)).card * a.r) ≤ 19 * (∑ q ∈ a.clean S, a.loss S q) := by
  let T := (a.clean S).filter (a.Heavy S)
  have ht : (G.filter (a.Strong S)).card ≤ T.card * 4 :=
    a.strong_le (fun f hf => h f (mem_filter.mp hf).1) (fun _ hf => (mem_filter.mp hf).2)
  have hc : (T.card : ℤ) * (a.D-13*a.r-1) ≤ ∑ q ∈ a.clean S, a.loss S q := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s := T) (filter_subset _ _)
      (by intros; apply loss_nn))
    apply sum_le_sum
    intro q hq
    exact (mem_filter.mp hq).2
  have := a.hr
  have := a.hd
  have hs := mul_le_mul_of_nonneg_left (show 320*a.r ≤ 19*(a.D-13*a.r-1) by omega)
    (Int.natCast_nonneg T.card)
  have hj := mul_le_mul_of_nonneg_right (show ((G.filter (a.Strong S)).card:ℤ) ≤ T.card * 4 by omega)
    (show 0 ≤ a.r by omega)
  linarith only [hs,hj,hc]

end Broadcast.Long.Params
end
