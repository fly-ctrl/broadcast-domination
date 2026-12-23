import Broadcast.Models

/-! Full periodic classification in the two ranges of Theorem B
with t ≥ 5. The right hand sides specify actual lattice cosets
and do not assume either periodicity or feasibility. -/
open Finset
noncomputable section
namespace Broadcast.Shell.Spec
open Grid
variable (a : Spec) {T : Set Pt} {p v : Pt} {b : Bool}

theorem optimal_perfect (hper : DoublyPeriodic T) (hc : Covers a.t a.r T)
    (hd : density T = delta a.t a.r) : a.Perfect T := by
  obtain ⟨n,hn,ht⟩ := hper.square
  rw [density_period hn ht,a.density_eq,div_eq_div_iff (by rw [box_card]; positivity)
    a.area_pos.ne',one_mul] at hd
  apply (a.balance hn ht hc).2
  have he : ((box n).card:ℝ)*a.r + (sites T n).card*4 =
      (sites T n).card*(mass a.t a.r:ℝ) := by
    rw [a.mass_area,← hd]
    ring
  exact_mod_cast he

theorem line (hf : a.Perfect T) (hc : Covers a.t a.r T) (hp : p ∈ T)
    (hs : Cross T p (a.step b)) (hv : a.Neighbor b v) (hv' : a.Neighbor b (-v)) (i : ℤ) :
    p+i • v ∈ T ∧ Cross T (p+i • v) (a.step b) := by
  induction i using Int.induction_on with
  | zero => simpa using And.intro hp hs
  | succ k ih =>
    rw [add_smul,one_smul,← add_assoc]
    exact a.propagate hf hc ih.1 ih.2 hv
  | pred k ih =>
    rw [sub_smul,one_smul,sub_eq_add_neg,← add_assoc]
    exact a.propagate hf hc ih.1 ih.2 hv'

theorem global_model (hf : a.Perfect T) (hc : Covers a.t a.r T) (hp : p ∈ T)
    (hs : Cross T p (a.step b)) : T = a.model p b := by
  have hm : a.model p b ⊆ T := by
    rintro q ⟨i,j,rfl⟩
    have h := a.line hf hc hp hs (v := a.step b) (Or.inl rfl) (Or.inr (Or.inl rfl)) i
    exact (a.line hf hc h.1 h.2 (v := turn (a.step b))
      (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) j).1
  refine Set.Subset.antisymm ?_ hm
  intro q hq
  obtain ⟨s,hs',hh⟩ := a.model_cover p b q
  have := a.demands
  obtain ⟨z,hz,hpos⟩ := exists_ne_zero_of_sum_ne_zero
    (by omega : (∑ z ∈ s, power a.t q z) ≠ 0)
  by_cases he : z = q
  · exact he ▸ hs' _ hz
  have hd := a.far_apart hf hc (hm (hs' _ hz)) hq he
  have := a.parameters
  unfold power at hpos
  omega

theorem characterize :
    (DoublyPeriodic T ∧ Covers a.t a.r T ∧ density T = delta a.t a.r) ↔
      ∃ p b, T = a.model p b := by
  constructor
  · rintro ⟨hp,hc,hd⟩
    have hf := a.optimal_perfect hp hc hd
    obtain ⟨p,ht⟩ := nonempty_of_cover hc (by have := a.demands; omega)
    obtain ⟨b,hs⟩ := a.cross hf hc ht
    exact ⟨p,b,a.global_model hf hc ht hs⟩
  · rintro ⟨p,b,rfl⟩
    exact ⟨a.model_periodic p b,a.model_cover p b,(a.model_density p b).trans a.density_eq.symm⟩

end Broadcast.Shell.Spec

namespace Broadcast.Grid

theorem classify_three_long {t : ℕ} (h : 5 ≤ t) (T : Set Pt) :
    (DoublyPeriodic T ∧ Covers t 3 T ∧ density T = delta t 3) ↔
    ∃ p b, T = (three t h).model p b := by
  have he := (three t h).characterize (T := T)
  rw [t_three] at he
  exact he

theorem classify_four_long {t : ℕ} (h : 5 ≤ t) (T : Set Pt) :
    (DoublyPeriodic T ∧ Covers t 4 T ∧ density T = delta t 4) ↔
    ∃ p b, T = (four t h).model p b := by
  have he := (four t h).characterize (T := T)
  rw [t_four] at he
  exact he

end Broadcast.Grid
end
