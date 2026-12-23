import Broadcast.Probe
/-! Kernel coefficients and the exceptional frequencies. -/
open Finset
noncomputable section
namespace Broadcast.Spectrum
open Raw

def trace (a : ℂ) := a+a⁻¹

variable {a b : ℂ} {t : ℕ}

theorem grad0 (ha : a ≠ 0) (hb : b ≠ 0) (v : Grid.Pt) :
    grad (χ a b) v = (trace a-trace b)*χ a b v := by
  simp [grad,trace,ex,ey,χ,zpow_add₀ ha,zpow_add₀ hb]
  ring

theorem grad1 (ha : a ≠ 0) (hb : b ≠ 0) (h : trace a = trace b) (v : Grid.Pt) :
    grad (fun p => (p.1:ℂ)*χ a b p) v = (a-a⁻¹)*χ a b v := by
  have hz := grad0 ha hb v
  rw [h,sub_self,zero_mul] at hz
  unfold grad at hz ⊢
  simp only [Prod.fst_add,Prod.fst_neg,Int.cast_add,Int.cast_neg,chi_add ha hb] at hz ⊢
  have ex' : χ a b ex = a := by simp [χ,ex]
  have ex'' : χ a b (-ex) = a⁻¹ := by simp [χ,ex]
  rw [ex',ex''] at hz ⊢
  simp only [ex,ey,Int.cast_one,Int.cast_zero] at hz ⊢
  linear_combination (v.1:ℂ)*hz

theorem grad2 (v : Grid.Pt) :
    grad (fun p => (p.1:ℂ)^2*χ (-1) (-1) p) v = -2*χ (-1) (-1) v := by
  have h : (-1:ℂ) ≠ 0 := by norm_num
  simp only [grad,Prod.fst_add,Prod.fst_neg,Int.cast_add,Int.cast_neg,chi_add h h]
  norm_num [ex,ey,χ]
  ring

theorem difference (t : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (trace a-trace b) * transform t a b = P t a - P t b := by
  have h := wave t (χ a b)
  have hu : (fun i : ℤ => χ a b (i,0)) = fun i => a^i := by ext i; simp [χ]
  have hv : (fun i : ℤ => χ a b (0,i)) = fun i => b^i := by ext i; simp [χ]
  rw [hu,hv] at h
  rw [P,P,← h,transform,mul_sum]
  exact sum_congr rfl fun v _ => by rw [grad0 ha hb,mul_left_comm]

theorem diagonal (t : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (he : trace a = trace b) :
    (a-a⁻¹)*transform t a b = Q t a := by
  have h := wave t (fun p => (p.1:ℂ)*χ a b p)
  simp only [χ,zpow_zero,mul_one,Int.cast_zero,zero_mul] at h
  have hz : probe t (fun _ => 0) = 0 := by simp [probe]
  rw [hz,sub_zero] at h
  rw [Q,← h,transform,mul_sum]
  exact sum_congr rfl fun v _ => by erw [grad1 ha hb he,mul_left_comm]

theorem double_minus (t : ℕ) : -2*transform t (-1) (-1) = R t (-1) := by
  have h := wave t (fun p => (p.1:ℂ)^2*χ (-1) (-1) p)
  simp only [χ,zpow_zero,mul_one,Int.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] at h
  have hz : probe t (fun _ => 0) = 0 := by simp [probe]
  rw [hz,sub_zero] at h
  rw [R,← h,transform,mul_sum]
  exact sum_congr rfl fun v _ => by erw [grad2,mul_left_comm]

theorem minus_nonzero (ht : 0 < t) : transform t (-1) (-1) ≠ 0 := by
  intro h
  have ha : (-1:ℂ) ≠ 0 := by norm_num
  have hp := P_diff ht ha
  have hq := diagonal t ha ha rfl
  have hr := double_minus t
  have hh := R_diff ht ha
  rw [h,mul_zero] at hq hr
  have hp' : P t (-1) = 0 := by linear_combination -hp/2
  rw [← hq,← hr,hp',← inv_pow,inv_neg,inv_one] at hh
  have hh' : (t:ℂ)*(-1)^t = 0 := by linear_combination hh/4
  exact (mul_ne_zero (by exact_mod_cast ht.ne') (pow_ne_zero _ ha)) hh'

theorem trace_eq (ha : a ≠ 0) (hb : b ≠ 0) :
    trace a = trace b ↔ a = b ∨ a*b = 1 := by
  have he : (trace a-trace b)*(a*b) = (a-b)*(a*b-1) := by
    unfold trace; field_simp; ring
  rw [← sub_eq_zero,← mul_eq_zero_iff_right (mul_ne_zero ha hb),he,
    mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem regular_zero (ht : 0 < t) (ha : Root (2*t) a) (hb : Root (2*t) b)
    (h : ¬ Forbidden a b) : transform t a b = 0 := by
  unfold Forbidden at h
  push Not at h
  have ha' := ha.nz (by omega)
  have hb' := hb.nz (by omega)
  have he := difference t ha' hb'
  rw [P_eq_zero ht ha h.1,P_eq_zero ht hb h.2.1,sub_self] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (mt (trace_eq ha' hb').mp
    (not_or.mpr h.2.2)))

end Broadcast.Spectrum
namespace Broadcast.Grid

theorem D_sufficient {t : ℕ} (ht : 0 < t) {T : Set Pt}
    (hp : AxisPeriods (2*t) T) (hl : BalancedLines (2*t) T) : ConstantRaw t T :=
  Spectrum.sufficient ht (fun _ _ => Spectrum.regular_zero ht) hp hl

end Broadcast.Grid
end
