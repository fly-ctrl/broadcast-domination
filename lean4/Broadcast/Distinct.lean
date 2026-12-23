import Broadcast.Orders
/-! The only exceptional small nonzero maxima, with our doubled
normalization, are 1, 2, 3. In the doubling case, use j=2 directly. -/
open Real
noncomputable section
namespace Broadcast.Spectrum
variable {m n q t : ℕ} {x a b : ℂ}

theorem first_height (ht : 0 < t) (hm : 1 < m) (hd : Distance (2*t) m q) :
    ‖P t (ζ m)‖ = height q (angle m) := by
  simpa using magnitude ht (by omega : 0 < m) (show 0 < 1 by decide) (by omega) hd

theorem height_two {x : ℝ} (hx : 0 < x) (hy : x ≤ π/2) :
    height 2 x = 4*cos x^2 := by
  have h := positive_sine hx hy
  have h' := sin_nonneg_of_mem_Icc (x:=2*x) ⟨by linarith,by linarith⟩
  rw [height,Nat.cast_ofNat,abs_of_nonneg h',sin_two_mul]
  field_simp
  ring

theorem small_value (ht : 0 < t) (hm : m=3 ∨ m=4 ∨ m=6) (hd : ¬m ∣ 2*t) :
    ‖P t (ζ m)‖ = if m=3 then 1 else if m=4 then 2 else 3 := by
  have h : 1 < m := by omega
  have hp := angle_pos (show 0 < m by omega)
  have hu := half_turn (show 0 < m by omega) (show 2*1 ≤ m by omega)
  rw [Nat.cast_one,one_mul] at hu
  obtain ⟨q,hq,hl,he⟩ := choose_close (show 0 < m by omega) hd
  rw [first_height ht h he]
  obtain ⟨k,hk⟩ := he
  rcases hm with rfl|rfl|rfl
  · rw [show q=1 by omega,height,Nat.cast_one,one_mul,abs_of_pos (positive_sine hp hu),
      div_self (positive_sine hp hu).ne',angle]
    norm_num [cos_pi_div_three]
  · rw [show q=2 by omega,height_two hp hu,angle]
    norm_num [cos_pi_div_four,div_pow,Real.sq_sqrt]
  · rw [show q=2 by omega,height_two hp hu,angle]
    norm_num [cos_pi_div_six,div_pow,Real.sq_sqrt]

theorem square_ζ (m : ℕ) : ζ (2*m)^2 = ζ m := by
  rw [ζ,ζ,← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem double_value (ht : 0 < t) (hm : 2 < m) (hd : ¬2*m ∣ 2*t) :
    P t (ζ (2*m)) ≠ P t (ζ m) := by
  have hp : 0 < 2*m := by omega
  obtain ⟨q,hq,hl,he⟩ := choose_close hp hd
  have hs := magnitude ht hp (show 0 < 2 by decide) (by omega) he
  rw [square_ζ] at hs
  have h₀ := first_height ht (by omega : 1 < 2*m) he
  intro h
  rw [h,hs] at h₀
  exact (first_strict (show 1 < 2 by decide) hq (angle_pos hp)
    (half_turn hp (by omega)) (half_turn hp hl)).ne h₀

theorem distinguish (ht : 0 < t) (hm : 2 < m) (hn : 2 < n)
    (hd : ¬m ∣ 2*t) (hf : ¬n ∣ 2*t) (he : P t (ζ m) = P t (ζ n)) : m = n := by
  have hr := restricted ht (by omega) (by omega) he hd
  have hs := restricted ht (by omega) (by omega) he.symm hf
  rw [Nat.gcd_comm n m] at hs
  have ha := Nat.gcd_dvd_left m n
  have hb := Nat.gcd_dvd_right m n
  by_cases h : 2 < m.gcd n
  · have hx := hr.classify_large h (by omega) ha
    have hy := hs.classify_large h (by omega) hb
    have hu : m ≠ 2*n := by
      rintro rfl
      exact double_value ht hn hd he
    have hv : n ≠ 2*m := by
      rintro rfl
      exact double_value ht hm hf he.symm
    omega
  · have hg := Nat.gcd_pos_of_pos_left n (show 0 < m by omega)
    have hx := hr.classify_small hg (by omega) ha hm
    have hy := hs.classify_small hg (by omega) hb hn
    have hh := congrArg norm he
    rw [small_value ht hx hd,small_value ht hy hf] at hh
    split_ifs at hh <;> first | omega | norm_num at hh

theorem order_large (hm : 0 < m) (ha : IsPrimitiveRoot a m) (hu : a ≠ 1)
    (hd : ¬m ∣ 2*t) : 2 < m := by
  by_contra! h
  interval_cases m
  · exact hu (by simpa using ha.pow_eq_one)
  · exact hd (dvd_mul_right ..)

theorem separate (ht : 0 < t) (hn : 0 < n) (ha : Root n a) (hb : Root n b)
    (he : P t a = P t b) (hu : a ≠ 1) (hv : b ≠ 1) (h : ¬ Similar a b) :
    Root (2*t) a ∧ Root (2*t) b := by
  rw [← P_zero_iff ht (ha.nz hn) hu,← P_zero_iff ht (hb.nz hn) hv,← he,and_self]
  by_contra hz
  have ha' := IsPrimitiveRoot.orderOf a
  have hb' := IsPrimitiveRoot.orderOf b
  have h₁ := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one ha) hn
  have h₂ := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hb) hn
  have hd : ¬ orderOf a ∣ 2*t := fun hd =>
    hz (P_eq_zero ht ((ha'.pow_eq_one_iff_dvd _).mpr hd) hu)
  have hf : ¬ orderOf b ∣ 2*t := fun hf =>
    hz (he.trans (P_eq_zero ht ((hb'.pow_eq_one_iff_dvd _).mpr hf) hv))
  have hx := order_large h₁ ha' hu hd
  have hy := order_large h₂ hb' hv hf
  have hh := match_first ht (by omega) (by omega) ha' hb' he hd hf
  exact h (hh.2 (distinguish ht hx hy hd hf hh.1))

end Broadcast.Spectrum
end
