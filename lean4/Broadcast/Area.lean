import Broadcast.Grid
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Broadcast.Plane

abbrev Pt := ℝ × ℝ

def det (A B : Pt) := A.1 * B.2 - B.1 * A.2

def mat (A B : Pt) : Pt →ₗ[ℝ] Pt :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![A.1, B.1; A.2, B.2]

theorem mat_apply (A B x : Pt) :
    mat A B x = (A.1*x.1 + B.1*x.2, A.2*x.1 + B.2*x.2) := by
  exact Matrix.toLin_finTwoProd_apply _ _ _ _ _

theorem mat_det (A B : Pt) : LinearMap.det (mat A B) = det A B := by
  rw [mat, LinearMap.det_toLin, Matrix.det_fin_two_of]
  rfl

def square (n : ℝ) : Set Pt := Set.Ico (-n) n ×ˢ Set.Ico (-n) n

theorem square_mem {n : ℝ} {p : Pt} :
    p ∈ square n ↔ (-n ≤ p.1 ∧ p.1 < n) ∧ (-n ≤ p.2 ∧ p.2 < n) := Iff.rfl

theorem square_area {n : ℝ} (hn : 0 ≤ n) :
    volume (square n) = ENNReal.ofReal (4*n^2) := by
  rw [square, MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ico, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

end Broadcast.Plane
end
