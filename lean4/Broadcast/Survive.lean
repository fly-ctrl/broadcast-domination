import Broadcast.ExactI
import Broadcast.ExactH
/-! The residue test of §29. Its gcd reduction works only for M > 16.
The test is periodic in C modulo 192, hence in t modulo 64. -/
namespace Broadcast.Grid.Index

def Survives (c : ℤ) : Prop :=
  let m := c/2
  let j := (3*m+8)/16
  let s := 3*m-16*j
  c%2=0 ∧ -4 ≤ s ∧ s ≤ 4 ∧ s≠0 ∧
    (m%2≠0 ∨ j%2≠0) ∧ (m%3≠0 ∨ j%3≠0)
instance (c : ℤ) : Decidable (Survives c) := by unfold Survives; dsimp; infer_instance

theorem primitive_small (m j : ℤ) (hm : 16 < m) (h₁ : -4 ≤ 3*m-16*j)
    (h₂ : 3*m-16*j ≤ 4) : Int.gcd j m=1 ↔ 3*m-16*j≠0 ∧
      (m%2≠0 ∨ j%2≠0) ∧ (m%3≠0 ∨ j%3≠0) := by
  constructor
  · intro h
    obtain ⟨a,b,he⟩ := Int.isCoprime_iff_gcd_eq_one.mpr h
    refine ⟨?_,?_,?_⟩
    · intro hh
      have hd : m ∣ 16 := ⟨3*a+16*b,by linear_combination -16*he-a*hh⟩
      exact hm.not_ge (Int.le_of_dvd (by decide) hd)
    · by_contra! hh
      have hg := Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero hh.2) (Int.dvd_of_emod_eq_zero hh.1)
      rw [h] at hg; revert hg; decide
    · by_contra! hh
      have hg := Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero hh.2) (Int.dvd_of_emod_eq_zero hh.1)
      rw [h] at hg; revert hg; decide
  · rintro ⟨hne,ha,hb⟩
    have hj := Int.gcd_dvd_left j m
    have hk := Int.gcd_dvd_right j m
    have hd := dvd_sub (dvd_mul_of_dvd_right hk 3) (dvd_mul_of_dvd_right hj 16)
    have hl : Int.gcd j m ≤ 4 := by
      rcases lt_or_gt_of_ne hne with hp|hp
      · have := Int.le_of_dvd (neg_pos.mpr hp) (dvd_neg.mpr hd); omega
      · have := Int.le_of_dvd hp hd; omega
    interval_cases ht : Int.gcd j m <;> norm_num at hj hk <;> omega

theorem survives_periodic (c k : ℤ) : Survives (c+192*k) ↔ Survives c := by
  unfold Survives
  dsimp
  have h : (c+192*k)/2=c/2+96*k := by omega
  rw [h,show (3*(c/2+96*k)+8)/16=(3*(c/2)+8)/16+18*k by omega,
    show 3*(c/2+96*k)-16*((3*(c/2)+8)/16+18*k)=3*(c/2)-16*((3*(c/2)+8)/16) by omega]
  omega

variable {t r : ℕ}

theorem class_small_residual (hc : ¬Class (C t r)) :
    e t r = 0 ∧ -4 ≤ 3*M t r-16*d t r ∧ 3*M t r-16*d t r ≤ 4 := by
  have he : e t r=0 := by unfold Class at hc; unfold e; omega
  rw [d,N,he]
  unfold Class at hc
  unfold e at he
  have hm : 3*C t r/32=3*M t r/16 := by unfold M; omega
  unfold M at *
  have hx : (3*(C t r/2+2*0)+8)/16=3*(C t r/2)/16 ∨
      (3*(C t r/2+2*0)+8)/16=3*(C t r/2)/16+1 := by omega
  rcases hx with hx|hx <;> rw [hx] <;> omega

theorem survives_iff (hm : 16 < M t r) :
    Survives (C t r) ↔ ¬Class (C t r) ∧ Int.gcd (d t r) (M t r)=1 := by
  by_cases hc : Class (C t r)
  · rw [iff_false_intro (show ¬(¬Class (C t r) ∧ Int.gcd (d t r) (M t r)=1) by tauto)]
    unfold Class at hc
    unfold Survives; dsimp
    rw [iff_false]
    rintro ⟨he,h₁,h₂,_⟩
    have hh : C t r=2*(C t r/2) := by omega
    have hx : (3*(C t r/2)+8)/16=3*C t r/32 ∨
        (3*(C t r/2)+8)/16=3*C t r/32+1 := by omega
    rcases hx with hx|hx <;> rw [hx] at h₁ h₂ <;> omega
  obtain ⟨he,ha,hb⟩ := class_small_residual hc
  rw [primitive_small _ _ hm ha hb,and_iff_right hc]
  unfold d N
  rw [he]
  unfold Survives
  dsimp
  have hh : d t r = (3*M t r+8)/16 := by simp [d,N,he]
  rw [hh] at ha hb
  change C t r%2=0 ∧ -4 ≤ 3*M t r-16*((3*M t r+8)/16) ∧ _ ↔ _
  unfold M at ha hb
  simp only [show C t r%2=0 from he,ha,hb,true_and,add_zero,M]

end Broadcast.Grid.Index
