import Broadcast.Sine
/-! Evaluation on primitive roots. 'P' here is twice the value used
in Section 18, so its norm is exactly 'height'. -/
open Real Finset
noncomputable section
namespace Broadcast.Spectrum

variable {m i j n t q : ℕ} {a : ℂ} {x : ℝ}

theorem P_inv (t : ℕ) (a : ℂ) : P t a⁻¹ = P t a := by
  unfold P probe
  apply sum_bij (fun i _ => -i)
  · intro i hi; rw [rim,mem_Icc] at *; omega
  · exact fun _ _ _ _ h => neg_injective h
  · intro i hi
    refine ⟨-i,?_,neg_neg i⟩
    rw [rim,mem_Icc] at *; omega
  · intro i _; simp [edge,zpow_neg]

theorem P_zero_iff (ht : 0 < t) (ha : a ≠ 0) (hu : a ≠ 1) :
    P t a = 0 ↔ Root (2*t) a := by
  refine ⟨fun h => ?_, fun h => P_eq_zero ht h hu⟩
  have h₀ := (P_diff ht ha).symm
  rw [h,mul_zero] at h₀
  rcases mul_eq_zero.mp h₀ with he|he
  · rw [Root,eq_neg_of_add_eq_zero_left he,pow_mul]; norm_num
  · rw [Root,two_mul,pow_add]
    exact (congrArg (a^t*·) (sub_eq_zero.mp he)).trans (mul_inv_cancel₀ (pow_ne_zero _ ha))

def turn (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)
def angle (m : ℕ) := π / m

theorem turn_norm (x : ℝ) : ‖turn x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
theorem turn_nz (x : ℝ) : turn x ≠ 0 := Complex.exp_ne_zero _
theorem turn_power (k : ℕ) (x : ℝ) : turn x ^ k = turn (k*x) := by
  simp only [turn,← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]

theorem turn_plus (x : ℝ) : turn x+(turn x)⁻¹ = 2*(cos x:ℂ) := by
  unfold turn
  rw [← Complex.exp_neg,← neg_mul,← Complex.ofReal_neg,
    Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,cos_neg,sin_neg,Complex.ofReal_neg]
  ring

theorem turn_minus (x : ℝ) : turn x-(turn x)⁻¹ = 2*(sin x:ℂ)*Complex.I := by
  unfold turn
  rw [← Complex.exp_neg,← neg_mul,← Complex.ofReal_neg,
    Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,cos_neg,sin_neg,Complex.ofReal_neg]
  ring

theorem ζ_turn (m j : ℕ) : ζ m ^ j = turn (2*(j*angle m)) := by
  rw [ζ,← Complex.exp_nat_mul,turn,angle]
  push_cast
  congr 1
  ring

theorem ratio (a : ℂ) (ha : a ≠ 0) (h : ‖a‖ = 1) :
    ‖a^2+1‖ = ‖a+a⁻¹‖ ∧ ‖a^2-1‖ = ‖a-a⁻¹‖ := by
  have hp : a^2+1 = a*(a+a⁻¹) := by rw [mul_add,mul_inv_cancel₀ ha,pow_two]
  have hm : a^2-1 = a*(a-a⁻¹) := by rw [mul_sub,mul_inv_cancel₀ ha,pow_two]
  rw [hp,hm,norm_mul,norm_mul,h,one_mul,one_mul]
  exact ⟨rfl,rfl⟩

theorem turn_value (ht : 0 < t) (hx : 0 < x) (hu : x ≤ π/2) :
    ‖P t (turn (2*x))‖ = height (2*t) x := by
  have h := congrArg norm (P_diff ht (turn_nz (2*x)))
  have hz : turn (2*x) = turn x ^ 2 := by rw [turn_power]; norm_num
  have ht' : turn (2*x) ^ t = turn ((2*(t:ℝ))*x) := by rw [turn_power]; congr 1; ring
  have hr := ratio (turn x) (turn_nz x) (turn_norm x)
  rw [norm_mul,norm_mul,ht',turn_minus,← show turn x ^ 2 = turn (2*x) from hz.symm] at h
  rw [hr.1,hr.2,turn_plus,turn_minus] at h
  have hs := positive_sine hx hu
  have hc := cos_nonneg_of_mem_Icc (x:=x) ⟨by linarith [pi_pos],hu⟩
  rw [hz]
  simp only [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
    abs_of_nonneg hc,mul_one,show ‖(2:ℂ)‖=(2:ℝ) by norm_num] at h
  unfold height
  push_cast
  field_simp
  linear_combination h/2

theorem angle_pos (hm : 0 < m) : 0 < angle m := by unfold angle; positivity
theorem half_turn (hm : 0 < m) (hj : 2*j ≤ m) : j*angle m ≤ π/2 := by
  rw [angle,← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<m)]
  have hh := mul_le_mul_of_nonneg_right (show 2*(j:ℝ) ≤ m by exact_mod_cast hj) pi_pos.le
  linarith

theorem multiple (hm : 0 < m) (j k : ℕ) : (m:ℝ)*k*(j*angle m) = (k*j:ℕ)*π := by
  unfold angle
  push_cast
  field_simp

theorem abs_shift (x : ℝ) (i : ℕ) : |sin (x+i*π)| = |sin x| := by
  rw [sin_add_nat_mul_pi,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]

def Distance (n m q : ℕ) := ∃ k, n = q + m*k ∨ n+q = m*k

theorem Distance.sin_eq (hm : 0 < m) (h : Distance n m q) (j : ℕ) :
    |sin (n*(j*angle m))| = |sin (q*(j*angle m))| := by
  obtain ⟨k,hk|hk⟩ := h
  · rw [hk,Nat.cast_add,add_mul,Nat.cast_mul,multiple hm,abs_shift]
  · have he : (n:ℝ) = -(q:ℝ) + m*k := by
      have he' : (n:ℝ) + q = (m:ℝ)*k := by exact_mod_cast hk
      linarith
    rw [he,add_mul,multiple hm,abs_shift,neg_mul,sin_neg,abs_neg]

theorem choose_close (hm : 0 < m) (hd : ¬m ∣ n) : ∃ q, 0 < q ∧ 2*q ≤ m ∧ Distance n m q := by
  have hh := Nat.mod_add_div n m
  have hl := Nat.mod_lt n hm
  have hp : n % m ≠ 0 := mt Nat.dvd_of_mod_eq_zero hd
  by_cases h : 2*(n%m) ≤ m
  · exact ⟨n%m,by omega,h,n/m,Or.inl hh.symm⟩
  · refine ⟨m-n%m,by omega,by omega,n/m+1,Or.inr ?_⟩
    rw [Nat.mul_add,Nat.mul_one]; omega

theorem magnitude (ht : 0 < t) (hm : 0 < m) (hj : 0 < j) (hu : 2*j ≤ m)
    (h : Distance (2*t) m q) : ‖P t (ζ m ^ j)‖ = height q (j*angle m) := by
  have hp := angle_pos hm
  rw [ζ_turn,turn_value ht (by positivity) (half_turn hm hu),height,height,h.sin_eq hm]

end Broadcast.Spectrum
end
