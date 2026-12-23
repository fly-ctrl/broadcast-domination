import Broadcast.Conjugates
/-! Diagonal roots of unity do not annihilate a kernel of strength
at least three. The norm estimate is strict even at strength four. -/
open IntermediateField
noncomputable section
namespace Broadcast.Spectrum

variable {t n : ℕ} {a b : ℂ}

theorem eq_Q (ht : 0 < t) (ha : a ≠ 0) (hq : Q t a = 0) :
    2*(a^t-(a^t)⁻¹) = (t:ℂ)*((a-a⁻¹)*(a^t+(a^t)⁻¹)) := by
  have hh := Q_diff ht ha
  rw [hq,mul_zero,zero_add] at hh
  apply mul_left_cancel₀ ha
  have hv : a*(a-a⁻¹) = a^2-1 := by rw [mul_sub,mul_inv_cancel₀ ha,pow_two]
  rw [mul_left_comm a (t:ℂ),← mul_assoc a (a-a⁻¹),hv]
  linear_combination (a-1)*hh - a*(P_diff ht ha)

theorem sep_inv (h : a ≠ 0) (h₁ : a ≠ 1) (h₂ : a ≠ -1) : a-a⁻¹ ≠ 0 := by
  intro he
  have hz := sub_eq_zero.mp he
  have : (a-1)*(a+1) = 0 := by
    rw [mul_comm,← sq_sub_sq,pow_two a,show a*a = 1 by exact (congrArg (a*·) hz).trans (mul_inv_cancel₀ h)]
    norm_num
  rcases mul_eq_zero.mp this with hh|hh
  · exact h₁ (sub_eq_zero.mp hh)
  · exact h₂ (eq_neg_of_add_eq_zero_left hh)

theorem not_three (hn : 0 < n) (h : Root n a) (h₁ : a ≠ 1) (h₂ : a ≠ -1) :
    Q 3 a ≠ 0 := by
  intro he
  have ha := h.nz hn
  have hh := eq_Q (by decide) ha he
  have huv : a^3-(a^3)⁻¹ = (a-a⁻¹)*((trace a)^2-1) := by unfold trace; field_simp; ring
  have huv' : a^3+(a^3)⁻¹ = (trace a)^3-3*trace a := by unfold trace; field_simp; ring
  rw [huv,huv'] at hh
  norm_num at hh
  have hp : (a-a⁻¹)*(trace a-2)*(3*(trace a)^2+4*trace a-1) = 0 := by
    linear_combination -hh
  have ht : trace a - 2 ≠ 0 := by
    intro hu
    have hz : (a-1)^2 = 0 := by
      calc
        _ = a*(trace a-2) := by unfold trace; field_simp; ring
        _ = 0 := by rw [hu,mul_zero]
    exact h₁ (sub_eq_zero.mp (sq_eq_zero_iff.mp hz))
  exact mul_ne_zero (mul_ne_zero (sep_inv ha h₁ h₂) ht) (trace_exclude hn h) hp

theorem small_diff (ht : 4 ≤ t) {z w : ℂ} (hz : ‖z‖ = 1) (_hw : w ≠ 0)
    (he : 2*(z-z⁻¹) = (t:ℂ)*w) (hf : z+z⁻¹ ≠ 0) : ‖w‖ < 1 := by
  have hh := parallelogram_law_with_norm ℝ z z⁻¹
  rw [norm_inv,hz] at hh
  have hlt : ‖z-z⁻¹‖ < 2 := by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hf)]
  have hn := congrArg norm he
  rw [norm_mul,norm_mul,Complex.norm_natCast,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num] at hn
  nlinarith [norm_pos_iff.mpr _hw,show (4:ℝ) ≤ t by exact_mod_cast ht]

theorem not_large (ht : 4 ≤ t) (hn : 0 < n) (h : Root n a) (h₁ : a ≠ 1) (h₂ : a ≠ -1) :
    Q t a ≠ 0 := by
  intro he
  have ha := h.nz hn
  have hh := eq_Q (by omega) ha he
  let K := ℚ⟮a⟯
  have hi : IsIntegral ℤ a := IsIntegral.of_pow hn (by rw [h]; exact isIntegral_one)
  let _ : FiniteDimensional ℚ K := adjoin.finiteDimensional (hi.tower_top : IsIntegral ℚ a)
  let z : K := AdjoinSimple.gen ℚ a
  have hz : K.val z = a := rfl
  have inj : Function.Injective K.val := K.val.injective
  have hp : z^n = 1 := inj (by rw [map_pow,hz,map_one]; exact h)
  let w := (z-z⁻¹)*(z^t+(z^t)⁻¹)
  have hw : 2*(z^t-(z^t)⁻¹) = (t:K)*w := by
    apply inj
    simp only [map_sub,map_add,map_mul,map_ofNat,map_natCast,map_pow,map_inv₀,w,hz]
    exact hh
  have hx : a^t+(a^t)⁻¹ ≠ 0 := by
    intro h0
    have h' : a^t = 0 := by rw [h0,mul_zero,mul_zero] at hh; linear_combination hh/4+h0/2
    exact (pow_ne_zero _ ha) h'
  have hv : z^t+(z^t)⁻¹ ≠ 0 := by
    intro h0
    apply hx
    simpa only [map_add,map_pow,map_inv₀,hz,map_zero] using congrArg K.val h0
  have hu : z-z⁻¹ ≠ 0 := by
    intro h0
    apply sep_inv ha h₁ h₂
    simpa only [map_sub,map_inv₀,hz,map_zero] using congrArg K.val h0
  have hne : w ≠ 0 := mul_ne_zero hu hv
  have hi' : IsIntegral ℤ z := IsIntegral.of_pow hn (by rw [hp]; exact isIntegral_one)
  have hj : IsIntegral ℤ z⁻¹ := IsIntegral.of_pow hn (by rw [inv_pow,hp,inv_one]; exact isIntegral_one)
  have hiw : IsIntegral ℤ w :=
    (hi'.sub hj).mul ((hi'.pow t).add (by rw [← inv_pow]; exact hj.pow t))
  apply hne
  apply unit_disk hiw
  intro σ
  have hm : ‖σ z‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,hp,map_one] : (σ z)^n = 1) hn.ne'
  apply small_diff ht (z := (σ z)^t) (by rw [norm_pow,hm,one_pow])
    (fun hs => hne (σ.injective (by simpa using hs)))
  · simpa only [map_mul,map_sub,map_pow,map_inv₀,map_natCast,map_ofNat] using congrArg σ hw
  · intro hs; apply hv; apply σ.injective; rw [map_add,map_inv₀,map_pow,map_zero]; exact hs

theorem no_diag (ht : 3 ≤ t) (hn : 0 < n) (ha : Root n a) (hb : Root n b)
    (he : trace a = trace b) (h₁ : a ≠ 1) : transform t a b ≠ 0 := by
  intro hz
  by_cases h₂ : a = -1
  · subst a
    have hx := (trace_eq (ha.nz hn) (hb.nz hn)).mp he
    have hy : b = -1 := hx.elim Eq.symm fun h => by linear_combination -h
    subst b
    exact minus_nonzero (by omega) hz
  have hq := (diagonal t (ha.nz hn) (hb.nz hn) he).symm
  rw [hz,mul_zero] at hq
  rcases ht.eq_or_lt with rfl|hg
  · exact not_three hn ha h₁ h₂ hq
  · exact not_large hg hn ha h₁ h₂ hq

end Broadcast.Spectrum
end
