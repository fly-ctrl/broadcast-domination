import Broadcast.Presentation
/-! A real cone containing all the parameters of Section 24. -/
noncomputable section
namespace Broadcast.Plane.Diagonal
open Linear

def A (k d : ℝ) : Pt := (5*k-4*d,0)
def B (k e d : ℝ) : Pt := (2*k-d,k+d+e)
def V (k d l : ℝ) : Pt := ((7*k-4*d-l)/2,(k+l)/2)
def shape (k e d l : ℝ) : Motif :=
  let a := 5*k-4*d
  let b := 3*k+e
  let c := k-2*d-e
  let f := 4*k-2*d
  let g := 3*k-2*d-l
  ⟨(a-b,a-c),(3*b-a,3*c-a),(2*f-a-b,2*g-a-c)⟩

structure Good (k e d l : ℝ) : Prop where
  kpos : 0 < k
  epos : 0 ≤ e
  dpos : 0 ≤ d
  lpos : 0 ≤ l
  lsmall : l < k
  lo : 2*e+4*d-l ≤ k
  hi : 2*e+2*d+l ≤ k
  bd : l ≤ e+d

variable {k e d l : ℝ}
theorem presentation (k e d l : ℝ) :
    Presents half (shape k e d l) (A k d) (B k e d) (V k d l) := by
  constructor <;> ext <;> simp [shape,half_apply,vec,A,B,V] <;> ring

namespace Good
variable (h : Good k e d l)
include h

theorem apart : Apart (A k d) (B k e d) (V k d l) := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := h
  constructor <;> dsimp [A,B,V] <;> linarith

theorem nonzero : det (shape k e d l).A (shape k e d l).B ≠ 0 := by
  have hh := h.apart.det_pos
  have he : det (shape k e d l).A (shape k e d l).B = -4*det (A k d) (B k e d) := by
    dsimp [shape,det,A,B]; ring
  linarith

theorem cover : Covers (2*k+e) (2*k+e) (pair (A k d) (B k e d) (V k d l)) := by
  have hp := presentation k e d l
  rw [← hp.image]
  apply transport half_scale
  have hh := h.apart
  have hd := h.nonzero
  apply full checkedF (hp.inj hd hh) (a:=e) (b:=d) (c:=l) h.kpos.le hd (R:=3*k+2*e)
  · obtain ⟨_,_,_,_,_,_,_,_⟩ := h
    dsimp only [shape]
    rw [abs_of_nonneg (by linarith : 0 ≤ 5*k-4*d-(3*k+e)),
      abs_of_nonneg (by linarith : 0 ≤ 3*(3*k+e)-(5*k-4*d))]
    linarith
  · obtain ⟨_,_,_,_,_,_,_,_⟩ := h
    dsimp only [shape]
    rw [abs_of_nonneg (by linarith : 0 ≤ 5*k-4*d-(k-2*d-e)),
      abs_of_nonpos (by linarith : 3*(k-2*d-e)-(5*k-4*d) ≤ 0)]
    linarith
  · intro x y
    obtain ⟨_,_,_,_,_,_,_,_⟩ := h
    simp [chartF,Patch.pattern,shape,holds_cons,holds_nil]
    all_goals (repeat' apply And.intro) <;> linarith

end Good
end Broadcast.Plane.Diagonal
end
