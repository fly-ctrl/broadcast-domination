import Broadcast.Rotation
import Broadcast.GridLattice

/-! Match the two orientations from the shell argument with the
rectangular-gap construction. Both have area k²+(k+r-2)². -/
open Finset
noncomputable section
namespace Broadcast.Grid
open Shell

theorem reverse_column (p u v : Pt) : coset p u (-v) = coset p u v := by
  ext q
  constructor <;> rintro ⟨i,j,rfl⟩ <;> exact ⟨i,-j,by simp⟩

theorem nonempty_of_cover {t r} {T : Set Pt} (h : Covers t r T) (hr : 0 < r) :
    T.Nonempty := by
  obtain ⟨s,hs,hh⟩ := h 0
  apply Set.Nonempty.mono (show (s:Set Pt) ⊆ T from fun _ => hs _)
  rw [coe_nonempty]
  by_contra! he
  simp [he] at hh
  omega
end Broadcast.Grid

namespace Broadcast.Shell.Spec
open Grid
variable (a : Spec)

def model (p : Pt) (b : Bool) := coset p (a.step b) (turn (a.step b))
def area : ℝ := (a.k:ℝ)^2 + (a.long:ℝ)^2

theorem long_eq : a.long = (a.k:ℤ) + a.r - 2 := by
  have := a.range
  unfold long D
  omega

theorem area_pos : 0 < a.area := by
  have hk := a.k_ge
  unfold area
  have : (0:ℝ) < a.k := by exact_mod_cast (show 0 < a.k by omega)
  positivity

theorem model_det (b : Bool) : (Grid.det (a.step b) (turn (a.step b)):ℝ) = a.area := by
  cases b <;> simp [Grid.det,turn,step,area] <;> ring

theorem det_ne (b : Bool) : Grid.det (a.step b) (turn (a.step b)) ≠ 0 := by
  intro h
  have hh := a.model_det b
  rw [h,Int.cast_zero] at hh
  exact a.area_pos.ne hh

theorem model_periodic (p : Pt) (b : Bool) : DoublyPeriodic (a.model p b) :=
  coset_periodic (a.det_ne b)

theorem model_density (p : Pt) (b : Bool) : density (a.model p b) = 1 / a.area := by
  rw [model,coset_density (a.det_ne b),a.model_det,abs_of_pos a.area_pos]

theorem model_cover (p : Pt) (b : Bool) : Covers a.t a.r (a.model p b) := by
  have hr := a.range
  let s := a.r-2
  have h := (construct (by omega : 0 < a.r) a.parameters.1
    (by unfold s; omega : s+s ≤ a.r) (by unfold s; omega) (by unfold s; omega)).1
  have hd : ((2*a.t-a.r:ℕ):ℝ) = (a.long:ℝ) + a.k := by
    rw [← a.parameters.2.2.2,long]; push_cast; ring
  have ht : (s:ℝ) = (a.long:ℝ) - a.k := by
    rw [long_eq]; unfold s; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h₁ : Plane.xy ((2*a.t-a.r:ℕ),s) = Plane.embed (a.step true) := by
    rw [Plane.xy_apply]
    ext <;> simp [Plane.embed,step,hd,ht]
  have h₂ : Plane.xy (-(s:ℝ),(2*a.t-a.r:ℕ)) = Plane.embed (-turn (a.step true)) := by
    rw [Plane.xy_apply]
    ext <;> simp [Plane.embed,step,turn,hd,ht] <;> ring
  rw [Plane.Gap.pattern,h₁,h₂,pull_lattice,reverse_column] at h
  have he := place_covers h p b
  rw [coset_placed] at he
  cases b
  · have hv : reflect false (turn (a.step true)) = -turn (a.step false) := by
      simp [step,turn,reflect]
    rw [hv,reverse_column] at he
    exact he
  · exact he

theorem mass_area : (mass a.t a.r:ℝ) = a.r*a.area+4 := by
  have := a.k_ge
  rw [mass_formula a.parameters.1,area,long_eq,t,Nat.cast_sub (by omega)]
  rcases a.demands with h|h <;> rw [h] <;> push_cast <;> ring

theorem density_eq : delta a.t a.r = 1 / a.area :=
  le_antisymm ((delta_le (a.model_cover 0 true)).trans_eq (a.model_density _ _))
    (a.lower a.area_pos a.mass_area)

end Broadcast.Shell.Spec
end
