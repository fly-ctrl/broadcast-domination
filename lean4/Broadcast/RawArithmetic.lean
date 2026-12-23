import Broadcast.StripCount
/-! §19. Number-theoretic form of the obstruction. A period square
of side 2t is already enough for necessity. For the construction
one Bézout witness covers both alternatives for t modulo three. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid
variable {t r u n s : ℕ} {T : Set Pt}

theorem raw_integer (t : ℕ) : 3*mass t t=t*(2*t^2+1) := by
  have he := raw_formula t
  rw [eq_div_iff (by norm_num),mul_comm] at he
  exact_mod_cast he

theorem raw_total (ht : 0<t) (hp : AxisPeriods (2*t) T) (he : ∀ p, rawSignal t T p=r) :
    (box t).card*r=(sites T t).card*mass t t := by
  have h := receipt_total ht (axis_repeats hp.1 hp.2) (le_refl t)
  simpa [receipt_raw,he] using h

theorem raw_integral (ht : 3≤t) (he : ∀ p, rawSignal t T p=r) :
    2*t^2+1 ∣ 3*r := by
  have hp := ((exact_D ht T).mp ⟨_,he⟩).1
  have hc := raw_total (by omega) hp he
  rw [box_card] at hc
  have hu : 4*t*(3*r) = (sites T t).card*(2*t^2+1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<t by omega)
    calc
      _ = 3*(4*t^2*r) := by ring
      _ = 3*((sites T t).card*mass t t) := by rw [hc]
      _ = (sites T t).card*(3*mass t t) := by ring
      _ = _ := by rw [raw_integer];ring
  have h2 : Nat.Coprime (2*t^2+1) 2 := Nat.coprime_two_right.mpr ⟨t^2,rfl⟩
  have h4 : Nat.Coprime (2*t^2+1) 4 := h2.pow_right 2
  have h₁ : Nat.Coprime (2*t^2+1) t := by
    rw [show 2*t^2+1=2*t*t+1 by ring]
    simp [Nat.Coprime]
  exact (h4.mul_right h₁).dvd_of_dvd_mul_left ⟨_,hu.trans (mul_comm _ _)⟩

theorem raw_factor (t r : ℕ) :
    (2*t^2+1)/Nat.gcd 3 (2*t^2+1) ∣ r ↔ 2*t^2+1 ∣ 3*r := by
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_pos_of_pos_left _ (by decide))]
  refine ⟨fun h => h.trans (mul_dvd_mul_right (Nat.gcd_dvd_left ..) _),fun h => ?_⟩
  rw [← Nat.gcd_mul_right]
  exact Nat.dvd_gcd h (dvd_mul_right ..)

theorem strip_axes (n : ℕ) (a : ℤ) (R : Finset ℤ) : AxisPeriods n (cyclic n a R) := by
  constructor
  · intro p
    simp [cyclic,res,show p.1+n-a*p.2=p.1-a*p.2+n by ring]
  · intro p
    simp [cyclic,res,show p.1-a*(p.2+n)=p.1-a*p.2+(-a)*n by ring]

theorem raw_strip_balanced (ht : 0<t) (hu : u≤t) (he : 3*r=(2*t^2+1)*u) :
    BalancedLines (2*t) (Strip.strip (2*t) 2 (2*u)) := by
  have hs : 2*u ≤ 2*t := by omega
  have hh : 3*(r:ℤ)=(2*(t:ℤ)^2+1)*u := by exact_mod_cast he
  apply (four_iff (by omega)).mpr
  refine ⟨2*u,?_⟩
  intro d hd p
  apply Strip.line (by omega) hs
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact ⟨2*u,0,by simp⟩
  · exact ⟨-(u:ℤ),0,by simp;ring⟩
  · refine ⟨2*r,-2*(t:ℤ)*u,?_⟩
    simp;linear_combination -2*hh
  · exact ⟨-2*(u:ℤ),0,by simp⟩

theorem raw_value (ht : 0<t) (hp : AxisPeriods (2*t) T) (he : ∀ p, rawSignal t T p=r) :
    density T * mass t t=r := by
  have hh := raw_total ht hp he
  have hb : (0:ℝ)<(box t).card := by rw [box_card];positivity
  rw [density_period ht (axis_repeats hp.1 hp.2),div_mul_eq_mul_div,div_eq_iff hb.ne',
    mul_comm (r:ℝ)]
  exact_mod_cast hh.symm

theorem raw_attain (ht : 3≤t) (hr : r≤mass t t) (he : 3*r=(2*t^2+1)*u) :
    let T := Strip.strip (2*t) 2 (2*u)
    (∀ p, rawSignal t T p=r) ∧ Covers t r T ∧ density T=(r:ℝ)/mass t t := by
  let T := Strip.strip (2*t) 2 (2*u)
  have h : 0<t := by omega
  have hm := raw_integer t
  have hu : u≤t := by
    apply le_of_mul_le_mul_left _ (show 0<2*t^2+1 by positivity)
    rw [←he,mul_comm _ t,←hm];omega
  have hp : AxisPeriods (2*t) T := strip_axes ..
  obtain ⟨s,hs⟩ := (exact_D ht T).mpr ⟨hp,raw_strip_balanced h hu he⟩
  have hy := raw_value h hp hs
  have hd : density T=(u:ℝ)/t := by
    rw [show T=cyclic (2*t) 2 (Ico (0:ℤ) (2*u:ℕ)) by rfl,cyclic_density (by omega) 2
      (fun j hj => by simp at hj;omega)]
    have hj : (Ico (0:ℤ) (2*u:ℕ)).card=2*u := by rw [Int.card_Ico];omega
    rw [hj];push_cast;field_simp
  have hv : density T*mass t t=(r:ℝ) := by
    rw [hd,div_mul_eq_mul_div,div_eq_iff (by positivity)]
    have hx : u*mass t t=r*t := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
      calc
        _ = u*(3*mass t t) := by ring
        _ = (2*t^2+1)*u*t := by rw [hm];ring
        _ = _ := by rw [←he];ring
    exact_mod_cast hx
  have he' : s=r := by exact_mod_cast hy.symm.trans hv
  subst s
  exact ⟨hs,raw_iff.mpr fun p => (hs p).ge,(eq_div_iff (by exact_mod_cast
    (mass_pos h le_rfl).ne')).mpr hv⟩

end Broadcast.Grid
end
