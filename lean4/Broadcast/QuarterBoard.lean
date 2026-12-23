import Broadcast.QuarterSound
import Broadcast.FiniteGrid
/-! Embed actual towers into each corner, with no wrap-around.
Each tower in the second outside row can reach only one receiver,
and can send just one unit to it. -/
namespace Broadcast.Quarter
open Finset Packed Grid Board

def rot (p : Pt) : Pt := (15-p.2,p.1)
def turn (S : Finset Pt) := S.image rot

theorem rot_inj : Function.Injective rot := by
  intro p q h; simp [rot,Prod.ext_iff] at *;omega

theorem rot_cycle (p : Pt) : rot (rot (rot (rot p)))=p := by simp [rot]

theorem turn_cycle (S : Finset Pt) : turn (turn (turn (turn S)))=S := by
  have he : rot ∘ rot ∘ rot ∘ rot=id := funext rot_cycle
  simp [turn,image_image,he]

theorem turn_mem {p : Pt} {S : Finset Pt} : rot p∈turn S ↔ p∈S :=
  by
    constructor
    · intro h;obtain ⟨q,hq,he⟩ := mem_image.mp h; rwa [← rot_inj he]
    · exact fun h => mem_image_of_mem _ h

theorem rot_ground {p : Pt} (hp : p∈ground 16 16) : rot p∈ground 16 16 := by
  simp [rot] at *;omega

theorem rot_power (p q : Pt) : power 3 (rot p) (rot q)=power 3 p q := by
  simp [rot,power,Grid.dist];omega

theorem turn_cover {S : Finset Pt} (hv : Cover 16 16 S) : Cover 16 16 (turn S) := by
  constructor
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact rot_ground (hv.1 hp)
  intro p hp
  have h := hv.2 _ (rot_ground (rot_ground (rot_ground hp)))
  conv_rhs => rw [turn,sum_image rot_inj.injOn]
  refine h.trans_eq (sum_congr rfl ?_)
  intro q _
  exact (rot_power _ q).symm.trans (by rw [rot_cycle])

def tile (S : Finset Pt) := selectCells (field.filter (fun i => point i∈S))
def pointX (i : ℕ) : Pt := (9,↑(i/11))
def pointY (i : ℕ) : Pt := (↑(i%11),9)
def bandX := inner.filter (fun i => i%11=7)
def bandY := inner.filter (fun i => i/11=7)
def extraX (S : Finset Pt) := selectCells (bandX.filter (fun i => pointX i∈S))
def extraY (S : Finset Pt) := selectCells (bandY.filter (fun i => pointY i∈S))

variable {S : Finset Pt} {i : ℕ} {q : Pt}

theorem tile_sub (S : Finset Pt) : tile S ≼ₘ board := by
  rw [board_eq];exact select_sub (filter_subset _ _)
theorem extraX_sub (S : Finset Pt) : extraX S ≼ₘ col7 := by
  rw [edges_eq.1];exact select_sub (filter_subset _ _)
theorem extraY_sub (S : Finset Pt) : extraY S ≼ₘ row7 := by
  rw [edges_eq.2.1];exact select_sub (filter_subset _ _)

def idx (p : Pt) := p.1.toNat+11*p.2.toNat
theorem at_idx (hq : q∈ground 16 16) (hu : q.1<9 ∧ q.2<9) :
    idx q∈field ∧ point (idx q)=q := by
  simp [point,idx,Prod.ext_iff] at *
  omega
theorem idx_point (i : ℕ) : idx (point i)=i := by simp [idx,point];omega

theorem interchange (S : Finset Pt) (s : Finset ℕ) (f : ℕ → Pt) (w : ℕ → ℕ) :
    ∑ j∈s.filter (fun j => f j∈S), w j =
      ∑ p∈S, ∑ j∈s, if f j=p then w j else 0 := by
  rw [sum_comm (s:=S),sum_filter]
  apply sum_congr rfl
  intro j hj;rw [sum_ite_eq]

theorem tower_at (hq : q∈ground 16 16) (w : ℕ → ℕ) :
    (∑ j∈field, if point j=q then w j else 0) =
    if q.1<9 ∧ q.2<9 then w (idx q) else 0 := by
  split
  · obtain ⟨hm,he⟩ := at_idx hq ‹_›
    rw [sum_eq_single_of_mem _ hm,if_pos he]
    intro j _ hj
    exact if_neg fun hh => hj (by rw [←hh,idx_point])
  · apply sum_eq_zero
    intro j hj
    apply if_neg
    intro he
    subst q; simp [point] at *;omega

theorem tile_sum (hs : S ⊆ ground 16 16) (w : ℕ → ℕ) :
    (∑ j∈cells (tile S), w j) =
    ∑ q∈S, if q.1<9 ∧ q.2<9 then w (idx q) else 0 := by
  rw [tile,cells_select (filter_subset _ _),interchange]
  exact sum_congr rfl fun q hq => tower_at (hs hq) w

def sideX (i : ℕ) (q : Pt) := if i%11=7 ∧ pointX i=q then 1 else 0
def sideY (i : ℕ) (q : Pt) := if i/11=7 ∧ pointY i=q then 1 else 0

theorem lane_x (S : Finset Pt) (hi : i∈inner) :
    lane (extraX S) i=∑ q∈S, sideX i q := by
  simp only [extraX,lane_select,mem_filter,bandX,hi,true_and,sideX,ite_and]
  by_cases h : i%11=7 <;> simp [h,sum_ite_eq]
theorem lane_y (S : Finset Pt) (hi : i∈inner) :
    lane (extraY S) i=∑ q∈S, sideY i q := by
  simp only [extraY,lane_select,mem_filter,bandY,hi,true_and,sideY,ite_and]
  by_cases h : i/11=7 <;> simp [h,sum_ite_eq]

theorem all_power (hi : i∈inner) (hq : q∈ground 16 16) :
    (if q.1<9 ∧ q.2<9 then sig i (idx q) else 0) + sideX i q + sideY i q =
    power 3 (point i) q := by
  by_cases hu : q.1<9 ∧ q.2<9
  · rw [if_pos hu,sig,(at_idx hq hu).2]
    have hx : pointX i≠q := by intro h;subst q;simp [pointX] at hu
    have hy : pointY i≠q := by intro h;subst q;simp [pointY] at hu
    simp [sideX,sideY,hx,hy]
  rw [if_neg hu]
  simp [sideX,sideY,pointX,pointY,point,Prod.ext_iff,power,Grid.dist] at *
  split_ifs <;> omega

theorem from_board (hv : Cover 16 16 S) : Admissible (tile S) (extraX S) (extraY S) := by
  refine ⟨tile_sub _,extraX_sub _,extraY_sub _,?_⟩
  intro i hi
  have hp : point i∈ground 16 16 := by simp [point] at *;omega
  rw [amountAt,tile_sum hv.1,lane_x _ hi,lane_y _ hi,←sum_add_distrib,←sum_add_distrib]
  exact (hv.2 _ hp).trans_eq (sum_congr rfl fun q hq => (all_power hi (hv.1 hq)).symm)

end Broadcast.Quarter
