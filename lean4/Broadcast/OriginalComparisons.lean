import Broadcast.OriginalValues
import Broadcast.RealBounds
import Broadcast.Comparisons
import Broadcast.PlaneLimit
/-! Further checks of the three different domains: finite costs as
cardinalities, the strict comparisons on the whole grid, and the
right-sided limit in the extended nonnegative reals. -/
open Filter Topology
open scoped ENNReal
noncomputable section
namespace Broadcast.Text

theorem old_floor {m n : ℕ} (hm : 16≤m) (hn : 16≤n) :
    (Board.old m n:ℤ) = ⌊((m:ℝ)+2)*(n+2)/5⌋-4 := by
  have h : 18*18≤(m+2)*(n+2) := Nat.mul_le_mul (by omega) (by omega)
  have he : 4≤(m+2)*(n+2)/5 := by omega
  have hf := Int.floor_div_natCast (((m+2)*(n+2):ℕ):ℝ) 5
  rw [Int.floor_natCast] at hf
  push_cast at hf
  rw [Board.old,Int.natCast_sub he,Int.natCast_ediv,hf]
  push_cast
  rfl

theorem rectangles {m n : ℕ} (hm : 8≤m) (hn : 8≤n) :
    ∃ k, IsLeast (boardCosts m n) k ∧
      ⌈(30*(m:ℝ)*n+27*m+27*n+24)/170⌉ ≤ (k:ℤ) ∧
      (16≤m → 16≤n →
        (k:ℤ) ≤ ⌊(3*(m:ℝ)*n+6*m+6*n)/17⌋-2 ∧ (k:ℤ) < ⌊((m:ℝ)+2)*(n+2)/5⌋-4) := by
  refine ⟨_,board_least m n,Board.lower_ceil hm hn,fun h₁ h₂ => ⟨Board.upper_floor h₁ h₂,?_⟩⟩
  rw [←old_floor h₁ h₂]
  exact_mod_cast Board.all_counterexamples h₁ h₂

theorem grid_inf (t r : ℕ) : sInf (gridValues t r)=Grid.delta t r := by
  unfold Grid.delta
  exact congrArg sInf (Set.ext fun d => grid_values t r d)

theorem plane_inf {s : ℝ} (hs : 0≤s) (r : ℝ) :
    sInf (planeValues s r)=Plane.delta s r := by
  unfold Plane.delta
  exact congrArg sInf (Set.ext fun d => plane_values hs r d)

theorem three_residues :
    let T := {p : Z | (p.1-4*p.2)%17 ∈ ({0,3,10} : Set ℤ)}
    onGrid 3 3 T ∧ upper T=3/17 ∧ upper T<sInf (gridValues 2 1) ∧
      IsLeast (gridValues 3 3) (upper T) := by
  have he : {p : Z | (p.1-4*p.2)%17 ∈ ({0,3,10} : Set ℤ)} =
      Grid.cyclic 17 4 {0,3,10} := by
    ext p; simp [Grid.cyclic,Grid.res]
  dsimp only
  rw [he,grid_iff,upper_eq,Grid.mod17.2,grid_inf,Grid.exact21]
  exact ⟨Grid.mod17.1,rfl,by norm_num,B.2.2.1⟩

theorem grid_strict {r : ℕ} (hr : 2≤r) :
    (∀ t : ℕ, 80*(r:ℤ) ≤ 2*t-r →
      sInf (gridValues (t+1) (r+2)) < sInf (gridValues t r)) ∧
    ¬∃ N, ∀ t : ℕ, N≤t → sInf (gridValues (t+1) (r+2)) = sInf (gridValues t r) := by
  simp only [grid_inf]
  exact ⟨fun _ h => Grid.strict_long hr (by omega),Grid.never_eventual hr⟩

theorem plane_strict {r : ℝ} (hr : 0<r) (ht : r≤1) :
    let s := 1-r/2
    sInf (planeValues 1 r) < ENNReal.ofReal (1/(2*s^2)) ∧
    Tendsto (fun ε : ℝ => sInf (planeValues s ε)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (1/(2*s^2)))) := by
  have hs : 0<1-r/2 := by linarith
  obtain ⟨h₁,h₂⟩ := Plane.counterexample hr ht
  simp only [plane_inf hs.le,plane_inf (show (0:ℝ)≤1 by norm_num)]
  constructor
  · have he := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0<1/(2*(1-r/2)^2))).mpr h₁
    rwa [ENNReal.ofReal_toReal (Plane.finite_delta hr ht)] at he
  · refine (ENNReal.tendsto_ofReal h₂).congr' ?_
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds hs)] with ε he hl
    exact ENNReal.ofReal_toReal (Plane.finite_delta he hl.le)

end Broadcast.Text
end
