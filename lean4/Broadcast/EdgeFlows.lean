import Broadcast.EdgeShift
/-! Exact conservation over a finite tower set. Both ends must be
occupied whenever a directed transfer fires. -/
noncomputable section
namespace Broadcast.Board.EdgeCost
open Grid Branch Finset

def Linked (h : Pt → ℤ) (a : Extra) : Prop :=
  a.link.aligned=true ∧ (0,true) ∈ a.link.recv.tests ∧
  ∀ p, (a.src == h p) = (a.dst == h (p + pos a.link.dir))

theorem recv_away {a : Gate} (h : (0,true) ∈ a.tests) {X : Config} (hx : X 0=false) :
    a.read (bits X)=0 := by
  have hm : a.matches (bits X)=false := by
    apply Bool.eq_false_iff.mpr
    intro he
    have := List.all_eq_true.mp he _ h
    simp [hx] at this
  simp [Gate.read,hm]

theorem link_eq {a : Extra} {h : Pt → ℤ} (ha : Linked h a) (S : Finset Pt) (p : Pt) :
    atDepth true (bits (look S p)) (h p) a =
    atDepth false (bits (look S (p + pos a.link.dir))) (h (p + pos a.link.dir)) a := by
  have hh := Edge.aligned_read ha.1 (look S (p + pos a.link.dir))
  simp only [Edge.bill,shift_look,add_neg_cancel_right] at hh
  simp only [atDepth,cond_true,cond_false,ha.2.2,hh]

theorem link_away {a : Extra} {h : Pt → ℤ} (ha : Linked h a) (S : Finset Pt)
    (s : Bool) (p : Pt) (hp : atDepth s (bits (look S p)) (h p) a ≠ 0) : p ∈ S := by
  by_contra he
  have hx : look S p 0=false := Bool.eq_false_iff.mpr (fun e => he (look_true.mp e))
  cases s
  · simp [atDepth,recv_away ha.2.1 hx] at hp
  · have hy := Edge.away ha.1 hx
    simp only [Edge.bill] at hy
    simp [atDepth,hy] at hp

theorem linked_total {h : Pt → ℤ} {L : List Extra} (hl : ∀ a ∈ L, Linked h a)
    (S : Finset Pt) :
    (∑ p ∈ S, ((amount true (bits (look S p)) (h p) L:ℤ) -
      amount false (bits (look S p)) (h p) L)) = 0 := by
  rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,sub_eq_zero]
  congr 1
  unfold amount
  apply match_each
  intro a ha
  exact matching (pos a.link.dir) (link_eq (hl _ ha) S) (link_away (hl _ ha) S true)
    (link_away (hl _ ha) S false)

theorem base_total (S : Finset Pt) : (∑ p ∈ S, baseNet (look S p)) = 0 := by
  apply linked_total (h:=fun _ => 0) (L:=original)
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  exact ⟨List.all_eq_true.mp D33.flow_alignment _ he,
    List.contains_iff_mem.mp (List.all_eq_true.mp base_endpoints _ he),fun _ => rfl⟩

theorem wall_total {v : Pt} (hv : v ∈ sides) {h : Pt → ℤ}
    (hh : ∀ p q, h (p+q) = h p + stepOf v q) (S : Finset Pt) :
    (∑ p ∈ S, wallNet v (h p) (look S p)) = 0 := by
  apply linked_total (h:=h) (L:=wall v)
  intro a ha
  obtain ⟨hl,hr,_,he⟩ := endpoints hv ha
  refine ⟨hl,hr,fun p => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,he,hh,add_left_inj]

theorem net_total (m n : ℕ) (S : Finset Pt) :
    (∑ p ∈ S, net (frame m n p) (look S p)) = 0 := by
  have l := wall_total (v:=Xaxis) (by decide) (h:=fun p => (frame m n p).L)
    (by intros; simp [frame,stepOf,Xaxis]) S
  have r := wall_total (v:=-Xaxis) (by decide) (h:=fun p => (frame m n p).R)
    (by intros; simp [frame,stepOf,Xaxis];omega) S
  have b := wall_total (v:=Yaxis) (by decide) (h:=fun p => (frame m n p).B)
    (by intros; simp [frame,stepOf,Yaxis]) S
  have u := wall_total (v:=-Yaxis) (by decide) (h:=fun p => (frame m n p).U)
    (by intros; simp [frame,stepOf,Yaxis];omega) S
  simp only [net,sum_add_distrib,← sum_mul,base_total,l,r,b,u]
  decide

theorem dual_rectangle (hall : ∀ d, Regular d → Priced d)
    {m n : ℕ} {S : Finset Pt} (hm : 8 ≤ m) (hn : 8 ≤ n) (h : Cover m n S) :
    ∑ p ∈ ground m n, ask (tag (frame m n p)) * scale (tag (frame m n p)) ≤ S.card * budget := by
  have hh := sum_le_sum (s:=S) fun p hp =>
    hall _ (regular_frame hm hn (h.1 hp)) _ (fits_frame h p) (look_true.mpr hp)
  rw [sum_add_distrib,net_total,add_zero,← Nat.cast_sum,sum_const,nsmul_eq_mul] at hh
  apply (sum_le_sum (s:=ground m n) (fun _ hp => receiver_price h hp)).trans
  rw [match_receivers]
  exact_mod_cast hh

end Broadcast.Board.EdgeCost
