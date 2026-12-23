import Broadcast.Rotated

/-! Integer linear forms in six real coordinates. This is an executable
representation, so every coefficient comparison can be reduced by the kernel. -/
namespace Broadcast.Linear

structure Form where
  x : ℤ
  y : ℤ
  p : ℤ
  h : ℤ
  t : ℤ
  u : ℤ
  deriving DecidableEq

structure Point where
  x : ℝ
  y : ℝ
  p : ℝ
  h : ℝ
  t : ℝ
  u : ℝ

def X : Form := ⟨1,0,0,0,0,0⟩
def Y : Form := ⟨0,1,0,0,0,0⟩
def P : Form := ⟨0,0,1,0,0,0⟩
def H : Form := ⟨0,0,0,1,0,0⟩
def T : Form := ⟨0,0,0,0,1,0⟩
def U : Form := ⟨0,0,0,0,0,1⟩

namespace Form
instance : Zero Form := ⟨⟨0,0,0,0,0,0⟩⟩
instance : Add Form := ⟨fun a b => ⟨a.x+b.x,a.y+b.y,a.p+b.p,a.h+b.h,a.t+b.t,a.u+b.u⟩⟩
instance : Sub Form := ⟨fun a b => ⟨a.x-b.x,a.y-b.y,a.p-b.p,a.h-b.h,a.t-b.t,a.u-b.u⟩⟩
instance : Neg Form := ⟨fun a => ⟨-a.x,-a.y,-a.p,-a.h,-a.t,-a.u⟩⟩

def times (n : ℤ) (a : Form) := Form.mk (n*a.x) (n*a.y) (n*a.p) (n*a.h) (n*a.t) (n*a.u)

noncomputable def val (a : Form) (v : Point) : ℝ :=
  a.x*v.x+a.y*v.y+a.p*v.p+a.h*v.h+a.t*v.t+a.u*v.u
variable (v : Point) (a b : Form)
@[simp] theorem zero : val 0 v = 0 := by change val ⟨0,0,0,0,0,0⟩ v = _; simp [val]
@[simp] theorem vx : val X v = v.x := by simp [val,X]
@[simp] theorem vy : val Y v = v.y := by simp [val,Y]
@[simp] theorem vp : val P v = v.p := by simp [val,P]
@[simp] theorem vh : val H v = v.h := by simp [val,H]
@[simp] theorem vt : val T v = v.t := by simp [val,T]
@[simp] theorem vu : val U v = v.u := by simp [val,U]

@[simp] theorem add : val (a+b) v = val a v + val b v := by
  change val ⟨a.x+b.x,a.y+b.y,a.p+b.p,a.h+b.h,a.t+b.t,a.u+b.u⟩ v = _
  simp only [val,Int.cast_add]; ring
@[simp] theorem sub : val (a-b) v = val a v - val b v := by
  change val ⟨a.x-b.x,a.y-b.y,a.p-b.p,a.h-b.h,a.t-b.t,a.u-b.u⟩ v = _
  simp only [val,Int.cast_sub]; ring
@[simp] theorem neg : val (-a) v = -val a v := by
  change val ⟨-a.x,-a.y,-a.p,-a.h,-a.t,-a.u⟩ v = _
  simp only [val,Int.cast_neg]; ring
@[simp] theorem mul (n : ℤ) : val (times n a) v = n*val a v := by
  simp only [times,val,Int.cast_mul]; ring

end Form

structure Tent where
  a : Form
  b : Form
  c : Form
  d : Form

def pyramid (t x y : Form) := Tent.mk (t+X-x) (t-X+x) (t+Y-y) (t-Y+y)

noncomputable def Tent.val (c : Tent) (v : Point) :=
  max (min (min (c.a.val v) (c.b.val v)) (min (c.c.val v) (c.d.val v))) 0

theorem Tent.nonneg (c : Tent) (v : Point) : 0 ≤ c.val v := le_max_right ..

theorem axis (t x y : ℝ) : min (t+x-y) (t-x+y) = t-|x-y| := by
  rcases le_total x y with h|h
  · rw [min_eq_left (by linarith),abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right (by linarith),abs_of_nonneg (sub_nonneg.mpr h)]; ring

theorem signal (v : Point) (t x y : Form) :
    (pyramid t x y).val v =
      max (t.val v-Plane.boxDist (v.x,v.y) (x.val v,y.val v)) 0 := by
  simp only [pyramid,Tent.val,Form.add,Form.sub,Form.vx,Form.vy,axis,Plane.boxDist]
  generalize |v.x-x.val v| = a
  generalize |v.y-y.val v| = b
  rcases le_total a b with h|h
  · rw [max_eq_right h,min_eq_right (by linarith)]
  · rw [max_eq_left h,min_eq_left (by linarith)]

theorem Tent.cases (c : Tent) (v : Point) :
    c.val v = max (c.a.val v) 0 ∨ c.val v = max (c.b.val v) 0 ∨
    c.val v = max (c.c.val v) 0 ∨ c.val v = max (c.d.val v) 0 := by
  unfold val
  simp only [min_def]
  split_ifs <;> simp

end Broadcast.Linear
