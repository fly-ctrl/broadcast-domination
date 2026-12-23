import Broadcast.Income
/-! Signed local coordinates for all four axes. -/
open Finset
namespace Broadcast.Shell
open Grid

abbrev Dir := Bool × Bool
def sg (s : Bool) (x : ℤ) := if s then x else -x
def loc (p : Pt) (e : Dir) (b : Bool) (x y : ℤ) : Pt :=
  if e.1 then (p.1+sg b y,p.2+sg e.2 x) else (p.1+sg e.2 x,p.2+sg b y)

def ax (p : Pt) (e : Dir) (x : ℤ) := loc p e true x 0
def opp (e : Dir) : Dir := (e.1,!e.2)
def perp (e : Dir) (b : Bool) : Dir := (!e.1,b)
def quad (e : Dir) (b : Bool) : Bool × Bool := if e.1 then (b,e.2) else (e.2,b)
def zone (p q : Pt) : Bool × Bool := (decide (p.1 < q.1),decide (p.2 < q.2))

@[simp] theorem sg_zero (s : Bool) : sg s 0 = 0 := by simp [sg]
@[simp] theorem sg_sg (s : Bool) (x : ℤ) : sg s (sg s x) = x := by cases s <;> simp [sg]
@[simp] theorem loc_ax (p : Pt) (e : Dir) (b : Bool) (x : ℤ) : loc p e b x 0 = ax p e x :=
  by simp [ax,loc]
@[simp] theorem ax_zero (p : Pt) (e : Dir) : ax p e 0 = p := by simp [ax,loc]
@[simp] theorem opp_ax (p : Pt) (e : Dir) (x : ℤ) : ax p (opp e) x = ax p e (-x) := by
  simp [loc,ax,opp,sg]
  split_ifs <;> simp_all

theorem loc_swap (p : Pt) (e : Dir) (b : Bool) (x y : ℤ) :
    loc p (perp e b) e.2 y x = loc p e b x y := by
  cases h : e.1 <;> simp [loc,perp,h]

theorem loc_neg (p : Pt) (e : Dir) (b : Bool) (x y : ℤ) :
    loc p e (!b) x y = loc p e b x (-y) := by
  cases b <;> simp [loc,sg]

theorem loc_dist (p : Pt) (e : Dir) (b : Bool) (x y u v : ℤ) :
    Grid.dist (loc p e b x y) (loc p e b u v) = (x-u).natAbs+(y-v).natAbs := by
  unfold loc sg Grid.dist
  split_ifs <;> dsimp <;> omega

@[simp] theorem loc_norm (p : Pt) (e : Dir) (b : Bool) (x y : ℤ) :
    Grid.dist (loc p e b x y) p = x.natAbs+y.natAbs := by
  simpa using loc_dist p e b x y 0 0

@[simp] theorem ax_norm (p : Pt) (e : Dir) (x : ℤ) :
    Grid.dist (ax p e x) p = x.natAbs := by simpa using loc_norm p e true x 0

theorem ax_dist (p : Pt) (e : Dir) (b : Bool) (x u v : ℤ) :
    Grid.dist (ax p e x) (loc p e b u v) = (x-u).natAbs+v.natAbs := by
  simpa using loc_dist p e b x 0 u v

theorem loc_inj {p : Pt} {e : Dir} {b : Bool} {x y u v : ℤ} :
    loc p e b x y = loc p e b u v ↔ x = u ∧ y = v := by
  rw [← zero_iff,loc_dist]
  omega

theorem ax_inj {p : Pt} {e d : Dir} {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (he : ax p e x = ax p d y) : e = d ∧ x = y := by
  rcases e with ⟨i,u⟩
  rcases d with ⟨j,v⟩
  cases i <;> cases j <;> cases u <;> cases v <;> simp [ax,loc,sg] at he ⊢ <;> omega

theorem zone_loc {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (p : Pt) (e : Dir) (b : Bool) :
    zone p (loc p e b x y) = quad e b := by
  rcases e with ⟨i,u⟩
  cases i <;> cases u <;> cases b <;> simp [zone,loc,quad,sg] <;> omega

theorem local_coords (p : Pt) (e : Dir) (b : Bool) (q : Pt) :
    ∃ u v, loc p e b u v = q := by
  by_cases hi : e.1 = true
  · exact ⟨sg e.2 (q.2-p.2),sg b (q.1-p.1),by simp [loc,hi]⟩
  · exact ⟨sg e.2 (q.1-p.1),sg b (q.2-p.2),by simp [loc,hi]⟩

theorem normalize (p q : Pt) :
    ∃ e b, ∃ u v : ℕ, v ≤ u ∧ loc p e b u v = q := by
  have eq (x : ℤ) : sg (decide (0 ≤ x)) (x.natAbs:ℤ) = x := by
    unfold sg
    split <;> simp only [decide_eq_true_eq] at * <;> omega
  let x := q.1-p.1
  let y := q.2-p.2
  let i := decide (0 ≤ x)
  let j := decide (0 ≤ y)
  rcases le_total x.natAbs y.natAbs with h|h
  · refine ⟨(true,j),i,y.natAbs,x.natAbs,h,?_⟩
    simp only [loc,if_true,i,j,eq]
    simp [x,y]
  · refine ⟨(false,i),j,x.natAbs,y.natAbs,h,?_⟩
    simp only [loc,Bool.false_eq_true,if_false,i,j,eq]
    simp [x,y]

end Broadcast.Shell
