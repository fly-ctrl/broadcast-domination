import Broadcast.Moments
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A nonzero algebraic integer cannot have all conjugates strictly
inside the open unit disk. Apply this inside a finite subfield of ℂ. -/
open Finset IntermediateField
noncomputable section
namespace Broadcast.Spectrum

theorem unit_disk {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {x : K}
    (hx : IsIntegral ℤ x) (h : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ < 1) : x = 0 := by
  classical
  by_contra he
  have hn := Algebra.norm_ne_zero_iff (R := ℚ) |>.mpr he
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx)
  have hz' : z ≠ 0 := by rintro rfl; simp at hz; exact hn hz.symm
  have hh : 1 ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ x)‖ := by
    rw [← hz]
    change 1 ≤ ‖algebraMap ℚ ℂ (z:ℚ)‖
    rw [map_intCast,Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hz'
  rw [Algebra.norm_eq_prod_embeddings,norm_prod] at hh
  have hlt : (∏ σ : K →ₐ[ℚ] ℂ, ‖σ x‖) < ∏ _ : K →ₐ[ℚ] ℂ, (1:ℝ) := by
    apply prod_lt_prod
    · exact fun σ _ => norm_pos_iff.mpr (fun hv => he (σ.injective (by simpa using hv)))
    · exact fun σ _ => (h σ).le
    · exact ⟨K.val,mem_univ _,h _⟩
  simp only [prod_const_one] at hlt
  exact hlt.not_ge hh

theorem weak_trace {z : ℂ} (hz : ‖z‖ = 1) (h : 3*(trace z)^2+4*trace z-1 = 0) :
    ‖trace z * (trace z+2)‖ < 1 := by
  have he : trace z = ((2*z.re:ℝ):ℂ) := by rw [trace,Complex.inv_eq_conj hz,Complex.add_conj]
  rw [he] at h ⊢
  have hr : 3*(2*z.re)^2+4*(2*z.re)-1 = 0 := by exact_mod_cast h
  let u := 2*z.re
  change 3*u^2+4*u-1 = 0 at hr
  have hu : -2 < u ∧ u < 1 := by
    constructor
    · by_contra! hv
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : u+2 ≤ 0) (by linarith : 3*u-2 ≤ 0)]
    · by_contra! hv
      nlinarith [mul_nonneg (by linarith : 0 ≤ u-1) (by linarith : 0 ≤ 3*u+7)]
  have hh : |u*(u+2)| < 1 := by rw [abs_lt]; constructor <;> nlinarith
  rw [show ((u:ℝ):ℂ)*((u:ℂ)+2) = ((u*(u+2):ℝ):ℂ) by push_cast; rfl,Complex.norm_real,Real.norm_eq_abs]
  exact hh

theorem trace_exclude {n : ℕ} (hn : 0 < n) {a : ℂ} (h : Root n a) :
    3*(trace a)^2+4*trace a-1 ≠ 0 := by
  intro he
  let K := ℚ⟮a⟯
  have hi : IsIntegral ℤ a := IsIntegral.of_pow hn (by rw [h]; exact isIntegral_one)
  let _ : FiniteDimensional ℚ K := adjoin.finiteDimensional (hi.tower_top : IsIntegral ℚ a)
  let z : K := AdjoinSimple.gen ℚ a
  have hz : K.val z = a := rfl
  have inj : Function.Injective K.val := K.val.injective
  have hp : z^n = 1 := inj (by rw [map_pow,hz,map_one]; exact h)
  let w := z+z⁻¹
  have hw : 3*w^2+4*w-1 = 0 := by
    apply inj
    simp only [map_sub,map_add,map_mul,map_ofNat,map_pow,map_zero,map_inv₀,w,hz]
    exact he
  have hw' : IsIntegral ℤ w :=
    (IsIntegral.of_pow hn (by rw [hp]; exact isIntegral_one : IsIntegral ℤ (z^n))).add
      (IsIntegral.of_pow hn (by rw [inv_pow,hp,inv_one]; exact isIntegral_one))
  have hh : w*(w+2) = 0 := by
    apply unit_disk (hw'.mul (hw'.add (by rw [show (2:K) = 1+1 by norm_num]; exact
      (isIntegral_one (R := ℤ) (B := K)).add (isIntegral_one (R := ℤ) (B := K)))))
    intro σ
    have hm : ‖σ z‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,hp,map_one] : (σ z)^n = 1) hn.ne'
    have he' : σ w = trace (σ z) := by simp [w,trace]
    simp only [map_mul,map_add,map_ofNat,he']
    apply weak_trace hm
    simpa [he',map_ofNat] using congrArg σ hw
  rcases mul_eq_zero.mp hh with hh|hh
  · rw [hh] at hw; norm_num at hw
  · rw [show w = -2 by linear_combination hh] at hw; norm_num at hw

end Broadcast.Spectrum
end
