import Broadcast.DualCone
import Broadcast.Reduction

/-! Two alternating lattice classes. The 25 centers checked here need
only provide a lower bound on the infinite configuration. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Plane

def oddIndex (v : Grid.Pt) := (v.1+v.2)%2 = 1

structure Motif where
  A : Pt
  B : Pt
  D : Pt

namespace Motif

def loc (M : Motif) (i : Grid.Pt) :=
  vec M.A M.B i.1 i.2 + if oddIndex i then M.D else 0

def towers (M : Motif) := Set.range M.loc

def Filled (M : Motif) (t r R : ℝ) := ∀ x y,
  -R ≤ x-M.D.1/2 → x-M.D.1/2 ≤ R → -R ≤ y-M.D.2/2 → y-M.D.2/2 ≤ R →
  Served t r M.towers (x,y)

end Motif
end Broadcast.Plane
end

namespace Broadcast.Linear
open Form Plane
def coords : List ℤ := [-2,-1,0,1,2]
def indices := coords.flatMap fun i => coords.map fun j => (i,j)
theorem distinct : indices.Nodup := by decide +kernel

structure Patch where
  ax : Form
  ay : Form
  bx : Form
  by' : Form
  dx : Form
  dy : Form
  power : Form
  demand : Form
  radius : Form
  domain : List Form

namespace Patch

def tents (F : Patch) : List Tent := indices.map fun i =>
  let x := times i.1 F.ax + times i.2 F.bx + if (i.1+i.2)%2 = 1 then F.dx else 0
  let y := times i.1 F.ay + times i.2 F.by' + if (i.1+i.2)%2 = 1 then F.dy else 0
  pyramid F.power x y

def rows (F : Patch) :=
  [times 2 (F.radius+X)-F.dx,times 2 (F.radius-X)+F.dx,
   times 2 (F.radius+Y)-F.dy,times 2 (F.radius-Y)+F.dy] ++ F.domain ++ [U]

def accepts (F : Patch) (p : Proof) := check F.rows F.demand F.tents [] p

noncomputable def pattern (F : Patch) (v : Point) : Motif :=
  ⟨(F.ax.val v,F.ay.val v),(F.bx.val v,F.by'.val v),(F.dx.val v,F.dy.val v)⟩

variable (F : Patch) (v : Point)
theorem light_sum :
    light v F.tents =
      ∑ i ∈ indices.toFinset, max (F.power.val v -
        boxDist (v.x,v.y) ((F.pattern v).loc i)) 0 := by
  rw [List.sum_toFinset _ distinct,light,tents,List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply,signal,pattern,Motif.loc,vec,oddIndex]
  by_cases hh : (i.1+i.2)%2 = 1 <;> simp [hh,mul_comm]

theorem accepts_sound {F : Patch} {p : Proof} (h : F.accepts p = true)
    (hv : Holds v F.rows) (hi : Function.Injective (F.pattern v).loc) :
    Served (F.power.val v) (F.demand.val v) (F.pattern v).towers (v.x,v.y) := by
  have hh := verified h hv
  rw [light_sum] at hh
  refine ⟨indices.toFinset.image (F.pattern v).loc,?_,?_⟩
  · intro _ hi
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    exact ⟨i,rfl⟩
  · rw [sum_image hi.injOn]; exact hh

theorem in_rows {v : Point} (hd : Holds v F.domain) (hu : 0 ≤ v.u)
    (h₁ : -F.radius.val v ≤ v.x-F.dx.val v/2) (h₂ : v.x-F.dx.val v/2 ≤ F.radius.val v)
    (h₃ : -F.radius.val v ≤ v.y-F.dy.val v/2) (h₄ : v.y-F.dy.val v/2 ≤ F.radius.val v) : Holds v F.rows := by
  intro a ha
  simp only [rows,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with ((rfl|rfl|rfl|rfl)|h)|rfl
  · norm_num; linarith
  · norm_num; linarith
  · norm_num; linarith
  · norm_num; linarith
  · exact hd a h
  · simpa

end Patch
end Broadcast.Linear
