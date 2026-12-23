import Broadcast.Wave

/-! Three finite summation identities. In particular the second
moment supplies the double-root case a = -1, where division by the
difference of opposite characters would fail. -/
open Finset
noncomputable section
namespace Broadcast.Spectrum

def P (t : ℕ) (a : ℂ) := probe t (fun i => a^i)
def Q (t : ℕ) (a : ℂ) := probe t (fun i => (i:ℂ)*a^i)
def R (t : ℕ) (a : ℂ) := probe t (fun i => (i:ℂ)^2*a^i)

variable {t : ℕ} {a : ℂ}

theorem probe_eq (ht : 0 < t) (F : ℤ → ℂ) :
    probe t F = 2*(∑ i ∈ rim t, F i) - F t - F (-t) := by
  have hs (i : ℤ) : (edge t i:ℂ)*F i =
      2*F i - (if i = t then F i else 0) - (if i = -(t:ℤ) then F i else 0) := by
    unfold edge
    split_ifs <;> first | omega | (push_cast; ring)
  rw [probe]
  simp_rw [hs,sum_sub_distrib,← mul_sum]
  have hm : (t:ℤ) ∈ rim t := mem_Icc.mpr (by omega)
  have hm' : -(t:ℤ) ∈ rim t := mem_Icc.mpr (by omega)
  simp [hm,hm']

theorem telescope (ht : 0 < t) (F : ℤ → ℂ) :
    probe t (fun i => F (i+1)-F i) =
    F (t+1)+F t-F (-(t:ℤ)+1)-F (-t) := by
  have he : ∑ i ∈ rim t, (F (i+1)-F i) = F (t+1)-F (-t) := by
    rw [rim,Int.Icc_eq_finset_map,sum_map]
    have hh := sum_range_sub (fun i : ℕ => F (-(t:ℤ)+i)) ((t:ℤ)+1- -t).toNat
    simp only [Nat.cast_add,Nat.cast_one,← add_assoc,Nat.cast_zero,add_zero] at hh
    rw [show -(t:ℤ)+(((t:ℤ)+1- -t).toNat:ℤ) = t+1 by omega] at hh
    exact hh
  rw [probe_eq ht,he]
  ring

theorem P_diff (ht : 0 < t) (ha : a ≠ 0) :
    (a-1)*P t a = (a+1)*(a^t-(a^t)⁻¹) := by
  have he := telescope ht (fun i => a^i)
  have hh (i : ℤ) : a^(i+1)-a^i = (a-1)*a^i := by rw [zpow_add₀ ha,zpow_one]; ring
  have hv : probe t (fun i => a^(i+1)-a^i) = (a-1)*P t a := by
    rw [P,probe,probe,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [hh,mul_left_comm]
  rw [hv] at he
  simp only [zpow_add₀ ha,zpow_one,zpow_neg,zpow_natCast] at he
  rw [he]; ring

theorem Q_diff (ht : 0 < t) (ha : a ≠ 0) :
    (a-1)*Q t a + a*P t a =
      a*(a^t-(a^t)⁻¹) + (t:ℂ)*(a+1)*(a^t+(a^t)⁻¹) := by
  let F : ℤ → ℂ := fun i => (i:ℂ)*a^i
  have he := telescope ht F
  have hv : probe t (fun i => F (i+1)-F i) = (a-1)*Q t a + a*P t a := by
    unfold Q P probe
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [F,Int.cast_add,Int.cast_one,zpow_add₀ ha,zpow_one]
    ring
  rw [hv] at he
  simp only [F,Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_natCast,
    zpow_add₀ ha,zpow_one,zpow_neg,zpow_natCast] at he
  rw [he]; ring

theorem R_diff (ht : 0 < t) (ha : a ≠ 0) :
    (a-1)*R t a + 2*a*Q t a + a*P t a =
    ((t:ℂ)+1)^2 * (a^t*a) + (t:ℂ)^2*a^t -
      (-(t:ℂ)+1)^2 * ((a^t)⁻¹*a) - (-(t:ℂ))^2*(a^t)⁻¹ := by
  let F : ℤ → ℂ := fun i => (i:ℂ)^2*a^i
  have he := telescope ht F
  have hv : probe t (fun i => F (i+1)-F i) =
      (a-1)*R t a + 2*a*Q t a + a*P t a := by
    unfold R Q P probe
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [F,Int.cast_add,Int.cast_one,zpow_add₀ ha,zpow_one]
    ring
  rw [hv] at he
  simpa only [F,Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_natCast,
    zpow_add₀ ha,zpow_one,zpow_neg,zpow_natCast] using he

theorem P_eq_zero (ht : 0 < t) (h : Root (2*t) a) (ha : a ≠ 1) : P t a = 0 := by
  have he := P_diff ht (h.nz (by omega))
  have hh : a^t = (a^t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add,← two_mul]; exact h
  rw [hh,inv_inv,← hh,sub_self,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr ha)

end Broadcast.Spectrum
end
