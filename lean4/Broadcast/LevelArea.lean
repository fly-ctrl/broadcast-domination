import Broadcast.SliceVolume
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact mass and a lower bound on the consecutive pair overlap.
We need only one inscribed square per level. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Broadcast.Plane.Mass

def cap (t r : ℝ) (x : Pt) := min r (max (t-boxDist x 0) 0)
def overlap (t r : ℝ) (A x : Pt) := claim r (cap t r x) (cap t r (x-A))
def bottom (t r : ℝ) (A x : Pt) := r-t+boxDist x A
def side (r h : ℝ) := min (r/3) (min (2*h) (2*(r-h)))

variable {t r p q : ℝ} {A : Pt}

theorem cap_depth (t : ℝ) (hr : 0 ≤ r) : cap t r = depth t r (fun _ => 0) := by
  ext x
  unfold cap depth
  rw [max_self,sub_zero,max_min_distrib_right,max_eq_left hr]

theorem overlap_depth (t : ℝ) (hr : 0 ≤ r) (A : Pt) :
    overlap t r A = depth t r (bottom t r A) := by
  ext x
  have he : boxDist (x-A) 0 = boxDist x A := by simp [boxDist]
  unfold overlap claim cap depth bottom
  rw [he]
  generalize boxDist x 0 = a
  generalize boxDist x A = b
  have hu := min_le_left r (max (t-b) 0)
  have hh := min_le_left r (max (t-a) 0)
  by_cases ha : t < a
  · rw [max_eq_right (show t-a ≤ 0 by linarith),min_eq_right hr,
        max_eq_right (show 0 + min r (max (t-b) 0)-r ≤ 0 by linarith)]
    exact (max_eq_right (sub_nonpos.mpr ((min_le_right _ _).trans
      ((sub_nonpos.mpr ha.le).trans (le_max_left ..))))).symm
  rw [max_eq_left (show 0 ≤ t-a by linarith)]
  by_cases hb : t < b
  · rw [max_eq_right (show t-b ≤ 0 by linarith), min_eq_right hr,
        max_eq_right (show min r (t-a)+0-r ≤ 0 by linarith [min_le_left r (t-a)])]
    exact (max_eq_right (sub_nonpos.mpr ((min_le_left _ _).trans
      (le_trans (by linarith : r ≤ r-t+b) (le_max_right ..))))).symm
  rw [max_eq_left (show 0 ≤ t-b by linarith)]
  congr 1
  rcases le_total r (t-b) with h|h
  · rw [min_eq_left h,max_eq_left (by linarith : r-t+b ≤ 0)]; ring
  · rw [min_eq_right h,max_eq_right (by linarith : 0 ≤ r-t+b)]; ring

theorem integrate_sq (t a b : ℝ) :
    (∫ x in a..b, (2*(t-x))^2) = 4/3*((t-a)^3-(t-b)^3) := by
  let F := fun x : ℝ => (-4/3)*(t-x)^3
  have hd (x : ℝ) : HasDerivAt F ((2*(t-x))^2) x := by
    have h := (((hasDerivAt_id' x).const_sub t).pow 3).const_mul (-4/3)
    convert h using 1
    all_goals first | rfl | (norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold F; ring

theorem cap_integral (hr : 0 ≤ r) (ht : r ≤ t) : Integrable (cap t r) ∧
    (∫ x, cap t r x) = r*((2*t-r)^2+r^2/3) := by
  rw [cap_depth t hr]
  have he := slicing t r (continuous_const (y:=(0:ℝ)))
  refine ⟨he.1,he.2.2.trans ?_⟩
  have hv : EqOn (footprint t (fun _ => 0)) (fun h => (2*(t-h))^2) (Icc 0 r) := by
    intro h hh
    have hs : slice t h (fun _ => 0) = box (-(t-h)) (t-h) := by
      ext x
      rw [mem_box]; exact and_iff_left hh.1
    rw [footprint,hs,box_volume,max_eq_left (by linarith [hh.2])]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc hv,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hr,integrate_sq]
  ring

theorem side_cont (r : ℝ) : Continuous (side r) := by unfold side; fun_prop
theorem side_integral (hr : 0 ≤ r) :
    (∫ h in Icc 0 r, side r h ^ 2) = 7*r^3/81 := by
  have hi : Continuous (fun x => side r x ^ 2) := (side_cont r).pow 2
  have hx : EqOn (fun h => side r h^2) (fun h => (2*(0-h))^2) (uIcc 0 (r/6)) := by
    rw [uIcc_of_le (by linarith)]
    rintro h ⟨hl,hu⟩
    dsimp only
    rw [side,min_eq_left (show 2*h ≤ 2*(r-h) by linarith),
      min_eq_right (by linarith : 2*h ≤ r/3)]; ring
  have hy : EqOn (fun h => side r h^2) (fun _ => (r/3)^2) (uIcc (r/6) (5*r/6)) := by
    rw [uIcc_of_le (by linarith)]
    rintro h ⟨hl,hu⟩
    dsimp only
    rw [side,min_eq_left (le_min (by linarith) (by linarith))]
  have hz : EqOn (fun h => side r h^2) (fun h => (2*(r-h))^2) (uIcc (5*r/6) r) := by
    rw [uIcc_of_le (by linarith)]
    rintro h ⟨hl,hu⟩
    dsimp only
    rw [side,min_eq_right (show 2*(r-h) ≤ 2*h by linarith),
      min_eq_right (by linarith : 2*(r-h) ≤ r/3)]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hr,
    ← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable _ (r/6))
      (hi.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (r/6) (5*r/6))
      (hi.intervalIntegrable _ _),intervalIntegral.integral_congr hx,
    intervalIntegral.integral_congr hy,intervalIntegral.integral_congr hz,
    integrate_sq,integrate_sq,intervalIntegral.integral_const,smul_eq_mul]
  ring

end Broadcast.Plane.Mass
end
