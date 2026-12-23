import Broadcast.FreeClass
import Broadcast.GridReduction
import Broadcast.PlaneReduction
/-! §§2 and 14. Decode each arbitrary bit from tower membership. Give
the ordinary window limit as well, without assuming a period. -/
open Filter Topology
open scoped ENNReal
noncomputable section

namespace Broadcast.Plane

theorem optimal_limit {t r : ℝ} {T : Set Pt} (ht : 0≤t) (hl : Local T)
    (hc : Covers t r T) (he : density T=delta t r) :
    Tendsto (fun n => ENNReal.ofReal (ratio T n)) atTop (𝓝 (delta t r)) :=
  tendsto_of_le_liminf_of_limsup_le (lower_bound_all hl ht hc).1 he.le

end Broadcast.Plane
namespace Broadcast.Grid

theorem optimal_limit {t r : ℕ} {T : Set Pt} (hc : Covers t r T) (he : density T=delta t r) :
    Tendsto (ratio T) atTop (𝓝 (delta t r)) :=
  tendsto_of_le_liminf_of_limsup_le (periodic_reduction hc).2.1 he.le
    (ratio_bound T) ⟨0,eventually_map.mpr (Eventually.of_forall (ratio_nonneg T))⟩

theorem chain_read : Function.Injective chain := by
  intro h g he
  funext i
  have hd := digit_bounds (h i)
  have ha := Int.emod_eq_of_lt (a:=digit (h i)) (b:=2) (by omega) (by omega)
  have hx := (chain_at h i _).mpr ha
  rw [he,chain_at,ha] at hx
  exact digit_unique hx

theorem pairs_read {h g : ℤ → Bool} {a b : ℤ → ℤ}
    (he : pairs h a=pairs g b) : h=g ∧ ∀ i, a i%3=b i%3 := by
  have hr (i : ℤ) : g i=h i ∧ b i%3=a i%3 := by
    have hl := (pair_lower h a i (a i-digit (h i))).mpr rfl
    have hu := (pair_upper h a i (a i+digit (h i))).mpr rfl
    rw [he,pair_lower] at hl
    rw [he,pair_upper] at hu
    simpa using both_digits (e:=h i) (f:=g i) (x:=a i) (y:=b i) (z:=0)
      (by simpa using hl) (by simpa using hu)
  exact ⟨funext fun i => (hr i).1.symm,fun i => (hr i).2.symm⟩

theorem free_sequences :
    Function.Injective chain ∧
    ∃ f : (ℤ → Bool) → Set Pt, Function.Injective f ∧ ∀ h,
      (∃ a, Phases h a ∧ a 0=0 ∧ f h=pairs h a) ∧
      Covers 3 4 (f h) ∧ Tendsto (ratio (f h)) atTop (𝓝 (2/9)) ∧
      (DoublyPeriodic (f h) ↔ Recurs h) ∧
      Covers 4 4 (chain h) ∧ Tendsto (ratio (chain h)) atTop (𝓝 (1/10)) ∧
      (DoublyPeriodic (chain h) ↔ Recurs h) := by
  choose a ha using fun h => all_bits h 0
  refine ⟨chain_read,fun h => pairs h (a h),fun _ _ he => (pairs_read he).1,?_⟩
  intro h
  have hp := (ha h).1
  refine ⟨⟨a h,hp,(ha h).2,rfl⟩,pairs_cover hp,?_,pairs_periodic hp,chain_cover h,?_,chain_periodic h⟩
  · rw [←exact34]
    exact optimal_limit (pairs_cover hp) ((pairs_density h (a h)).trans exact34.symm)
  rw [←exact44]
  exact optimal_limit (chain_cover h) ((chain_density h).trans exact44.symm)

end Broadcast.Grid
end
