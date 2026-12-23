import Broadcast.Presentation
/-! The two translates, at the required extension step λ=1. -/
noncomputable section
namespace Broadcast.Plane.Near
open Linear

def A (C j e : ℝ) : Pt := (3*C/2-e/2-4*j,0)
def B (C j e : ℝ) : Pt := ((C-e)/2-j,j)
def V (C j e b : ℝ) : Pt := (C-e-(5*j-b)/2,(j-b)/2)
def shape (C j e b : ℝ) : Motif :=
  ⟨(C/2-2*j,C/2-j),(2*j-e/2,-j-e/2),(-e/2,b-e/2)⟩

theorem presentation (C j e b : ℝ) :
    Presents xy (shape C j e b) (A C j e) (B C j e) (V C j e b) := by
  constructor <;> ext <;> simp [shape,xy_apply,vec,A,B,V] <;> ring

theorem accepted {e b : ℤ} (he : e=0 ∨ e=1) (hb : b=0 ∨ b=1) :
    ∃ p, (chartH e b).accepts p = true := by
  rcases he with rfl|rfl <;> rcases hb with rfl|rfl
  · exact ⟨_,checkedH00⟩
  · exact ⟨_,checkedH01⟩
  · exact ⟨_,checkedH10⟩
  · exact ⟨_,checkedH11⟩

variable {C j t : ℝ} {e b : ℤ}
theorem cover (hc : 96 ≤ C) (hj : |j-3*C/16| ≤ C/160)
    (ht : 13*C/40 ≤ t) (ht' : t ≤ C/3) (he : e=0 ∨ e=1) (hb : b=0 ∨ b=1) :
    Covers t (4*t-C) (pair (A C j e) (B C j e) (V C j e b)) := by
  have hp := presentation C j e b
  have h₁ : 0 ≤ (e:ℝ) ∧ (e:ℝ) ≤ 1 := by exact_mod_cast (show 0 ≤ e ∧ e ≤ 1 by omega)
  have h₂ : 0 ≤ (b:ℝ) ∧ (b:ℝ) ≤ 1 := by exact_mod_cast (show 0 ≤ b ∧ b ≤ 1 by omega)
  rw [abs_le] at hj
  have ha : Apart (A C j e) (B C j e) (V C j e b) := by
    constructor <;> dsimp [A,B,V] <;> linarith
  have hd : det (shape C j e b).A (shape C j e b).B ≠ 0 := by
    have hh : det (shape C j e b).A (shape C j e b).B = -det (A C j e) (B C j e) := by
      dsimp [shape,det,A,B]; ring
    linarith only [hh,ha.det_pos]
  obtain ⟨p,hw⟩ := accepted he hb
  rw [← hp.image,image_covers]
  apply full hw (hp.inj hd ha) (a:=j) (b:=1/4) (c:=t) (u:=C/960) (by linarith) hd
    (R:=C/4+e/4)
  · dsimp [shape]
    rw [abs_of_nonneg (by linarith : 0 ≤ C/2-2*j),
      abs_of_nonneg (by linarith : 0 ≤ 2*j-e/2)]
    linarith
  · dsimp [shape]
    rw [abs_of_nonneg (by linarith : 0 ≤ C/2-j),abs_of_nonpos (by linarith : -j-e/2 ≤ 0)]
    linarith
  · intro x y
    simp [chartH,Patch.pattern,shape,holds_cons,holds_nil,Motif.mk.injEq,Prod.ext_iff]
    all_goals (repeat' apply And.intro) <;> linarith

end Broadcast.Plane.Near
end
