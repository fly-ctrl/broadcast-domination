import Broadcast.Unfold
/-! Section 21. The lattice excess is at least one whole pair integral.
No a priori bounds on multiplicities enter the estimate. -/
open MeasureTheory Finset
open scoped ENNReal Classical
noncomputable section
namespace Broadcast.Plane.Mass
variable {A B : Pt} {t r : ℝ}

theorem mass_claims (ht : r ≤ t) (hr : 0 < r) (hd : det A B ≠ 0) (ha : 0 < A.1)
    (hc : ∀ x, Served t r (lattice A B) x) :
    |det A B| * r + (∫ x, overlap t r A x) ≤ r*((2*t-r)^2+r^2/3) := by
  let s := (finite_near hd (hr.le.trans ht)).toFinset
  have hs (p : Pt) : p ∈ s ↔ p ∈ lattice A B ∧ nearby t A B p := Set.Finite.mem_toFinset _
  have h₁ := sum_int hd (cap_integral hr.le ht).1 hs (fun x h => cap_vanish hr.le x h.le)
  have h₂ := sum_int hd (overlap_integrable t hr.le A) hs (fun x h => overlap_vanish hr.le A x h.le)
  have hf : volume (tile A B 0) ≠ ∞ := by rw [tile_area]; finiteness
  have hi : IntegrableOn (fun _ => r) (tile A B 0) := integrableOn_const hf
  have he : ∀ x ∈ tile A B 0, r + ∑ p ∈ s, overlap t r A (p+x) ≤ ∑ p ∈ s, cap t r (p+x) := by
    intro x hx
    let u := fun p => cap t r (p+x)
    have hv (p : Pt) (hp : p ∈ s) (h : 0 < u (p-A)) : p-A ∈ s := by
      refine (hs _).mpr ⟨?_,near_of_ball hx ?_⟩
      · rw [sub_eq_add_neg]
        exact lattice_add ((hs _).mp hp).1 (lattice_neg (lattice_A _ _))
      · by_contra! hz
        exact h.ne' (cap_vanish hr.le _ hz.le)
    have hh := claims s u (· - A) (fun p => -p.1) (by intro p _; simp [ha])
      (fun _ => cap_nonneg t hr.le _) (fun _ => min_le_left ..) (cap_sum hr.le hx hs (hc x)) hv
    simpa only [u,overlap,sub_add_eq_add_sub] using hh
  have h₃ := setIntegral_mono_on (hi.add h₂.1) h₁.1 (tile_measurable hd 0) he
  simp only [Pi.add_apply,integral_add hi h₂.1,setIntegral_const,measureReal_def,tile_area,
    ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul,h₂.2,h₁.2,(cap_integral hr.le ht).2] at h₃
  exact h₃

theorem mass_bound (ht : r ≤ t) (hr : 0 < r) (hd : det A B ≠ 0) (ha : 0 < A.1)
    (hc : ∀ x, Served t r (lattice A B) x) :
    |det A B| ≤ (2*t-r)^2+r^2/3 := by
  have hn : 0 ≤ ∫ x, overlap t r A x := integral_nonneg (fun _ => le_max_right ..)
  apply le_of_mul_le_mul_left _ hr
  linarith only [hn,mass_claims ht hr hd ha hc]

theorem shortest_bound (ht : r ≤ t) (hr : 0 < r) (hd : det A B ≠ 0) (ha : 0 < A.1)
    (hb : 0 ≤ A.2) (hab : A.2 ≤ A.1) (hc : ∀ x, Served t r (lattice A B) x)
    (hh : (2*t-r)^2+r^2/4 ≤ |det A B|) : 2*t-r-r/3 < A.1 := by
  by_contra! h
  have h₁ := mass_claims ht hr hd ha hc
  have h₂ := cost hr.le ht ha.le hb h (hab.trans h)
  have h₃ := mul_le_mul_of_nonneg_right hh hr.le
  linarith only [h₁,h₂,h₃,pow_pos hr 3]

end Broadcast.Plane.Mass
end
