import Broadcast.PhaseSignal
/-! Compute all residue counts together by appending each distance
shell once. The two intercepts on the horizontal axis occur once. -/
open Finset
namespace Broadcast.Grid.Inverse
variable {t d i j : ℕ} {e : ℤ} {q : Pt}

def column (t i : ℕ) : List Pt :=
  let x := (i:ℤ)-t
  let y := ((t-x.natAbs:ℕ):ℤ)
  if y=0 then [(x,y)] else [(x,y),(x,-y)]

def edge (t : ℕ) : List Pt := (List.range (2*t+1)).flatMap (column t)

theorem column_nodup (t i : ℕ) : (column t i).Nodup := by
  unfold column;dsimp only
  split <;> simp
  omega

theorem column_x (hq : q∈column t i) : q.1=(i:ℤ)-t := by
  unfold column at hq;dsimp only at hq
  split at hq <;> simp [Prod.ext_iff] at hq <;> tauto

theorem edge_nodup (t : ℕ) : (edge t).Nodup := by
  rw [edge,List.nodup_flatMap]
  refine ⟨fun i _ => column_nodup _ _,?_⟩
  apply List.Pairwise.imp _ List.nodup_range
  intro i j hij q hi hj
  exact hij (by have := column_x hi; have := column_x hj;omega)

theorem edge_mem : q∈edge t ↔ dist q 0=t := by
  rw [edge,List.mem_flatMap]
  constructor
  · rintro ⟨i,hi,hq⟩
    rw [List.mem_range] at hi
    unfold column at hq;dsimp only at hq
    split at hq <;> simp [Prod.ext_iff] at hq <;> simp [dist] <;> omega
  · intro h
    simp [dist] at h
    refine ⟨(q.1+t).toNat,List.mem_range.mpr (by omega),?_⟩
    unfold column;dsimp only
    split <;> simp [Prod.ext_iff] <;> omega

theorem edge_size (t : ℕ) : (edge t).length = if t=0 then 1 else 4*t := by
  have he : ball (t+1)=ball t ∪ (edge t).toFinset := by
    ext x; simp [edge_mem];omega
  have hdis : Disjoint (ball t) (edge t).toFinset := by
    apply Finset.disjoint_left.mpr
    intro q hq hq';simp [edge_mem] at *;omega
  have h := congrArg Finset.card he
  rw [card_union_of_disjoint hdis,List.toFinset_card_of_nodup (edge_nodup _),
    ball_next,diamond_card] at h
  cases t with
  | zero => rfl
  | succ t =>
    rw [ball_next,diamond_card] at h
    rw [if_neg (by omega)]
    nlinarith

theorem tally_next (d : ℕ) (e : ℤ) (i t : ℕ) :
    tally d e i (t+1)=tally d e i t + ((edge t).map (hit d e i)).sum := by
  have he : ball (t+1)=ball t ∪ (edge t).toFinset := by
    ext x; simp [edge_mem];omega
  have hdis : Disjoint (ball t) (edge t).toFinset := by
    apply Finset.disjoint_left.mpr
    intro q hq hq';simp [edge_mem] at *;omega
  rw [tally,tally,he,sum_union hdis,List.sum_toFinset _ (edge_nodup t)]

def bump (d : ℕ) (e : ℤ) (bins : Array ℕ) (q : Pt) :=
  bins.modify (phase d e q) (·+1)

theorem step_bins (B : Array ℕ) (l : List Pt) (d : ℕ) (e : ℤ) :
    (l.foldl (bump d e) B).size=B.size ∧
    ∀ i (hi : i<B.size) (hi' : i<(l.foldl (bump d e) B).size),
      (l.foldl (bump d e) B)[i]=B[i]+(l.map (hit d e i)).sum := by
  induction l generalizing B with
  | nil => simp
  | cons q l ih =>
    rw [List.foldl_cons]
    obtain ⟨hs,h⟩ := ih (bump d e B q)
    have he : (bump d e B q).size=B.size := Array.size_modify
    refine ⟨hs.trans he,?_⟩
    intro i hi hi'
    rw [h i (by rw [he];exact hi) hi']
    simp only [bump,Array.getElem_modify,List.map_cons,List.sum_cons,hit]
    split_ifs <;> omega

end Broadcast.Grid.Inverse
