import Broadcast.FamilyF
import Broadcast.GridPair
/-! The integer parameters of Theorem F. All three vectors are in
the original coordinates. -/
open scoped ENNReal
noncomputable section
namespace Broadcast.Grid.Diagonal
open Plane.Diagonal

def k (t : ℕ) := t/2
def e (t : ℕ) := t%2
def d (t : ℕ) := if t=6 then 1 else (k t+4-4*e t)/8
def P (t : ℕ) : Pt := (5*(k t:ℤ)-4*d t,0)
def Q (t : ℕ) : Pt := (2*(k t:ℤ)-d t,k t+(d t:ℤ)+e t)
def W (t : ℕ) : Pt := (3*(k t:ℤ)+((k t/2:ℕ):ℤ)-2*d t,((k t+1)/2:ℕ))
def D (t : ℕ) : ℝ := (5*(k t:ℝ)-4*d t)*(k t+(d t:ℝ)+e t)
def towers (t : ℕ) := pair (P t) (Q t) (W t)
def plane (t : ℕ) := lifted (P t) (Q t) (W t)

variable {t : ℕ}
theorem param (ht : 4 ≤ t) : Good (k t) (e t) (d t) (k t % 2 : ℕ) := by
  have hn : 2*e t+4*d t ≤ k t+k t%2 ∧ 2*e t+2*d t+k t%2 ≤ k t ∧ k t % 2 ≤ e t+d t := by
    simp only [d,k,e]
    by_cases h : t ≤ 7
    · interval_cases t <;> decide
    split_ifs <;> omega
  refine ⟨?_,by positivity,by positivity,by positivity,?_,?_,?_,?_⟩
  · exact_mod_cast (show 0 < k t by unfold k; omega)
  · exact_mod_cast (show k t%2 < k t by unfold k; omega)
  · rw [sub_le_iff_le_add]; exact_mod_cast hn.1
  · exact_mod_cast hn.2.1
  · exact_mod_cast hn.2.2

theorem map_P (t : ℕ) : Plane.embed (P t) = A (k t) (d t) := by simp [P,A,Plane.embed]
theorem map_Q (t : ℕ) : Plane.embed (Q t) = B (k t) (e t) (d t) := by simp [Q,B,Plane.embed]
theorem map_W (t : ℕ) : Plane.embed (W t) = V (k t) (d t) (k t%2:ℕ) := by
  have h₁ : (k t:ℝ) = 2*((k t/2:ℕ):ℝ)+(k t%2:ℕ) := by exact_mod_cast
    (show k t = 2*(k t/2)+k t%2 by omega)
  have h₂ : 2*(((k t+1)/2:ℕ):ℝ) = (k t:ℝ)+(k t%2:ℕ) := by exact_mod_cast
    (show 2*((k t+1)/2) = k t+k t%2 by omega)
  ext <;> simp only [Plane.embed,W,V,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
    Int.cast_natCast] <;> linarith

theorem split_pair (ht : 4 ≤ t) : Split (P t) (Q t) (W t) := by
  rw [Split,map_P,map_Q,map_W]
  exact (param ht).apart

theorem plane_cover (ht : 4 ≤ t) : Plane.Covers t t (plane t) := by
  have he : 2*(k t:ℝ)+e t = t := by exact_mod_cast (show 2*k t+e t=t by unfold k e; omega)
  have h := (param ht).cover
  rw [he] at h
  rwa [plane,lifted,map_P,map_Q,map_W]

theorem product (t : ℕ) : ((P t).1:ℝ)*(Q t).2 = D t := by simp [P,Q,D]
theorem pos (ht : 4 ≤ t) : 0 < D t := by
  rw [← product]
  have hh := split_pair ht
  exact mul_pos (Plane.Apart.px hh) ((Plane.Apart.vy hh).trans (Plane.Apart.vq hh))

theorem grid_cover (ht : 4 ≤ t) : Covers t t (towers t) := pair_covers (plane_cover ht)

theorem density_eq (ht : 4 ≤ t) : density (towers t) = 2/D t := by
  rw [towers,(split_pair ht).density_eq,product]

theorem plane_density (ht : 4 ≤ t) : Plane.density (plane t) = ENNReal.ofReal (2/D t) := by
  rw [plane,lifted,Plane.Apart.density_eq (split_pair ht)]
  simp only [Plane.embed,product]

theorem upper (ht : 4 ≤ t) : delta t t ≤ 2/D t :=
  (delta_le (grid_cover ht)).trans_eq (density_eq ht)

end Broadcast.Grid.Diagonal
end
