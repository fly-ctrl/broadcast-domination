import Broadcast.QuarterBoard
/-! The four charts together charge exactly nineteen units per tower. -/
namespace Broadcast.Quarter
open Finset Packed Grid Board

variable {S : Finset Pt}

theorem count_zone (s : Finset ℕ) (hs : s ⊆ field) (f : ℕ → Pt)
    (g : Pt → ℕ) (P : Pt → Prop) [DecidablePred P] (hv : S ⊆ ground 16 16)
    (hf : ∀ i∈s, g (f i)=i ∧ P (f i))
    (hg : ∀ q ∈ground 16 16, P q → g q∈s ∧ f (g q)=q) :
    count (selectCells (s.filter fun i => f i∈S)) = ∑ q∈S, if P q then 1 else 0 := by
  have ht := (filter_subset (fun i => f i∈S) s).trans hs
  have hh : selectCells (s.filter fun i => f i∈S) ≼ₘ board := by
    rw [board_eq];exact select_sub ht
  rw [count_cells hh,cells_select ht,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply card_bij' (fun i _ => f i) (fun q _ => g q)
  · intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).2,(hf i (mem_filter.mp hi).1).2⟩
  · intro q hq
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    obtain ⟨h3,h4⟩ := hg q (hv h1) h2
    exact mem_filter.mpr ⟨h3,h4.symm ▸ h1⟩
  · intro i hi;exact (hf i (mem_filter.mp hi).1).1
  · intro q hq
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    exact (hg q (hv h1) h2).2

theorem x_number (hs : S ⊆ ground 16 16) :
    count (extraX S)=∑ q∈S, if q.1=9 ∧ q.2<8 then 1 else 0 := by
  apply count_zone bandX ((filter_subset _ _).trans sub_field) pointX
    (fun q => 7+11*q.2.toNat) (fun q => q.1=9 ∧ q.2<8) hs
  · intro i hi;simp [bandX,pointX] at *;omega
  · intro q hq hp;simp [bandX,pointX,Prod.ext_iff] at *;omega

theorem y_number (hs : S ⊆ ground 16 16) :
    count (extraY S)=∑ q∈S, if q.2=9 ∧ q.1<8 then 1 else 0 := by
  apply count_zone bandY ((filter_subset _ _).trans sub_field) pointY
    (fun q => q.1.toNat+77) (fun q => q.2=9 ∧ q.1<8) hs
  · intro i hi;simp [bandY,pointY] at *;omega
  · intro q hq hp;simp [bandY,pointY,Prod.ext_iff] at *;omega

theorem six_number (hs : S ⊆ ground 16 16) :
    count (tile S &&& col6)=∑ q∈S, if q.1=6 ∧ q.2<8 then 1 else 0 := by
  let s := inner.filter (fun i => i%11=6)
  have he : (tile S &&& col6)=selectCells (s.filter fun i => point i∈S) := by
    apply lane_ext
    intro i
    rw [lane_and,lane_col6,tile,lane_select,lane_select]
    by_cases hi : i∈inner
    · simp only [mem_filter,s,hi,sub_field hi,true_and]
      split_ifs <;> first | rfl | tauto
    · simp [s,hi]
  rw [he]
  apply count_zone s ((filter_subset _ _).trans sub_field) point idx
    (fun q => q.1=6 ∧ q.2<8) hs
  · intro i hi;rw [idx_point];simp [s,point] at *;omega
  · intro q hq hp
    have hu := at_idx hq (by omega)
    refine ⟨?_,hu.2⟩
    simp [s,idx] at *;omega

theorem same_number (h : Cover 16 16 S) :
    count (extraY S)=count (tile (turn S) &&& col6) := by
  rw [six_number (turn_cover h).1,y_number h.1,turn,sum_image rot_inj.injOn]
  apply sum_congr rfl
  intro q _; simp [rot,show 15-q.2=6 ↔ q.2=9 by omega]

def weight (q : Pt) :=
  (if q.1<9 ∧ q.2<9 then unitCost (idx q) else 0) +
  (if q.1=9 ∧ q.2<8 then 1 else 0) + (if q.2=9 ∧ q.1<8 then 1 else 0)
def cost (S : Finset Pt) := score (tile S)+count (extraX S)+count (extraY S)

theorem cost_eq (hv : Cover 16 16 S) : cost S=∑ q∈S, weight q := by
  rw [cost,score_eq (tile_sub S),tile_sum hv.1,x_number hv.1,y_number hv.1,
    ←sum_add_distrib,←sum_add_distrib];rfl

def four (q : Pt) := weight q+weight (rot q)+weight (rot (rot q))+weight (rot (rot (rot q)))

theorem four_identity : ∀ a b : Fin 16, four ((a.val:ℤ),(b.val:ℤ))=19 := by
  decide +kernel

theorem nineteen {q : Pt} (h : q∈ground 16 16) : four q=19 := by
  exact (congrArg four (fin_pt h)).symm.trans (four_identity (fin h).1 (fin h).2)

theorem bill_sum (hv : Cover 16 16 S) :
    cost S + cost (turn S) + cost (turn (turn S)) + cost (turn (turn (turn S))) =
      19*S.card := by
  have h1 := turn_cover hv
  have h2 := turn_cover h1
  have h3 := turn_cover h2
  rw [cost_eq hv,cost_eq h1,cost_eq h2,cost_eq h3]
  simp only [turn,sum_image rot_inj.injOn,←sum_add_distrib]
  trans ∑ _q∈S, (19:ℕ)
  · exact sum_congr rfl fun q hq => nineteen (hv.1 hq)
  · simp [mul_comm]

end Broadcast.Quarter
