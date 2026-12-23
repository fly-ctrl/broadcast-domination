import Broadcast.PowerMap

/-! A version of the needed sine quotient bound for integer multiples.
When the larger argument passes π, compare **the other quotient** at
π/(2j). This avoids both calculus and numerical estimates on π. -/
open Finset Real
noncomputable section
namespace Broadcast.Spectrum

def harmonic (q i : ℕ) : ℝ := (q:ℝ) - 1 - 2*i

theorem sum_cosine (q : ℕ) {x : ℝ} (h : 0 < sin x) :
    sin (q*x)/sin x = ∑ i ∈ range q, cos (harmonic q i*x) := by
  let f (i : ℕ) := sin (((q:ℝ)-2*i)*x)
  have e (i : ℕ) : 2*sin x*cos (harmonic q i*x) = f i - f (i+1) := by
    dsimp [f,harmonic]
    push_cast
    rw [sin_sub_sin]
    ring_nf
  have hh := sum_range_sub' f q
  simp only [← e,← mul_sum] at hh
  have he : f 0 = sin (q*x) := by simp [f]
  have hf : f q = -sin (q*x) := by
    rw [← sin_neg]; unfold f; congr 1; ring
  rw [he,hf] at hh
  rw [div_eq_iff h.ne']
  linear_combination -hh/2

theorem quotient_mono (q : ℕ) {x y : ℝ} (hx : 0 < sin x) (hy : 0 < sin y)
    (hx' : 0 ≤ x) (hxy : x ≤ y) (hq : q*y ≤ π) :
    sin (q*y)/sin y ≤ sin (q*x)/sin x := by
  rw [sum_cosine _ hx,sum_cosine _ hy]
  apply sum_le_sum
  intro i hi
  have hb : |harmonic q i| ≤ (q:ℝ) := by
    rw [harmonic,abs_le]
    have h : (i:ℝ) + 1 ≤ q := by exact_mod_cast (mem_range.mp hi)
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i]
  rw [← cos_abs,← cos_abs (harmonic q i*x),abs_mul,abs_mul,
    abs_of_nonneg hx',abs_of_nonneg (hx'.trans hxy)]
  have hu := (mul_le_mul_of_nonneg_right hb (hx'.trans hxy)).trans hq
  have hv := mul_le_mul_of_nonneg_left hxy (abs_nonneg (harmonic q i))
  have hw := mul_nonneg (abs_nonneg (harmonic q i)) hx'
  exact antitoneOn_cos ⟨hw,hv.trans hu⟩ ⟨hw.trans hv,hu⟩ hv

theorem positive_sine {x : ℝ} (h : 0 < x) (h' : x ≤ π/2) : 0 < sin x :=
  sin_pos_of_mem_Ioo ⟨h,by linarith [pi_pos]⟩

theorem high_angle {j q : ℕ} {x : ℝ} (hj : 0 < j) (hx : 0 < x)
    (hy : j*x ≤ π/2) (hq : q*x ≤ π/2) (h : π ≤ q*(j*x)) : sin x ≤ sin (q*x)*sin (j*x) := by
  have h₁ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hp : (0:ℝ) < j := by positivity
  let u := π/2 / j
  have hu : 0 < u := by unfold u; positivity
  have he : (j:ℝ)*u = π/2 := mul_div_cancel₀ _ hp.ne'
  have hlu : u ≤ π/2 := by nlinarith
  have hlx : x ≤ u := (mul_le_mul_iff_right₀ hp).mp (by rwa [he])
  have hlq : u ≤ q*x := (mul_le_mul_iff_right₀ hp).mp (by rw [he,mul_left_comm]; linarith [pi_pos])
  have hsu := positive_sine hu hlu
  have hsx := positive_sine hx (hlx.trans hlu)
  have ha := quotient_mono j hsx hsu hx.le hlx (by rw [he]; linarith [pi_pos])
  rw [div_le_div_iff₀ hsu hsx,he,sin_pi_div_two,one_mul,mul_comm (sin _)] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right
    (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hq hlq)
    (positive_sine (by positivity) hy).le)

theorem sine_bound {j q : ℕ} {x : ℝ} (hj : 0 < j) (hx : 0 < x)
    (hy : j*x ≤ π/2) (hq : q*x ≤ π/2) :
    |sin (q*(j*x))|/sin (j*x) ≤ sin (q*x)/sin x := by
  have h₁ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hxy : x ≤ j*x := by nlinarith
  have hsx := positive_sine hx (hxy.trans hy)
  have hsy := positive_sine (hx.trans_le hxy) hy
  rcases le_total ((q:ℝ)*(j*x)) π with h|h
  · rw [abs_of_nonneg (sin_nonneg_of_mem_Icc ⟨by positivity,h⟩)]
    exact quotient_mono q hsx hsy hx.le hxy h
  · rw [div_le_div_iff₀ hsy hsx]
    exact (mul_le_of_le_one_left hsx.le (abs_sin_le_one _)).trans (high_angle hj hx hy hq h)

def height (q : ℕ) (x : ℝ) := 2*(|sin (q*x)|/sin x * cos x)
theorem first_strict {j q : ℕ} {x : ℝ} (hj : 1 < j) (hp : 0 < q) (hx : 0 < x)
    (hy : j*x ≤ π/2) (hq : q*x ≤ π/2) : height q (j*x) < height q x := by
  have h₁ : (1:ℝ) < j := by exact_mod_cast hj
  have hxy : x < j*x := by nlinarith
  have hsx := positive_sine hx (hxy.le.trans hy)
  have hsq := positive_sine (by positivity) hq
  unfold height
  rw [abs_of_pos hsq]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (sine_bound (by omega) hx hy hq)
    (cos_lt_cos_of_nonneg_of_le_pi hx.le (by linarith [pi_pos]) hxy)
    (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hy⟩) (div_pos hsq hsx)) (by norm_num)

end Broadcast.Spectrum
end
