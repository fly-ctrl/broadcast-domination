import Broadcast.FirstPeriod
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Finite Fourier separation on a common axis period n.
The cell is [0,n)². Exponents in shifts may be negative. -/
open Finset
noncomputable section
namespace Broadcast.Spectrum
open Grid
abbrev Array2 := Pt → ℂ
def band (n : ℕ) := Ico (0:ℤ) (n:ℤ)
def cell (n : ℕ) : Finset Pt := band n ×ˢ band n
def modCell (n : ℕ) (p : Pt) : Pt := (p.1 % (n:ℤ),p.2 % (n:ℤ))
def Repeats (n : ℕ) (f : Array2) := ∀ p q, f (p+n • q) = f p

def Root (n : ℕ) (a : ℂ) := a^n = 1
def χ (a b : ℂ) (p : Pt) := a^p.1 * b^p.2
def coeff (n : ℕ) (a b : ℂ) (f : Array2) := ∑ p ∈ cell n, χ a b p * f p

variable {n : ℕ} {f g : Array2} {a b : ℂ}

theorem Root.nz (h : Root n a) (hn : 0 < n) : a ≠ 0 := by
  rintro rfl
  simp [Root,zero_pow hn.ne'] at h

theorem Root.power (h : Root n a) (j : ℕ) : Root n (a^j) := by
  rw [Root,← pow_mul,mul_comm,pow_mul,show a^n = 1 from h,one_pow]

theorem Root.inverse (h : Root n a) : Root n a⁻¹ := by simp [Root,inv_pow,show a^n = 1 from h]

theorem Root.shift (h : Root n a) (hn : 0 < n) (i k : ℤ) :
    a^(i+n*k) = a^i := by
  rw [zpow_add₀ (h.nz hn),zpow_mul,zpow_natCast,show a^n = 1 from h,one_zpow,mul_one]

theorem Root.mod (h : Root n a) (hn : 0 < n) (i : ℤ) :
    a^(i%(n:ℤ)) = a^i := by
  simpa only [Int.emod_add_mul_ediv] using (h.shift hn (i%n) (i/n)).symm

theorem chi_add (ha : a ≠ 0) (hb : b ≠ 0) (p q : Pt) :
    χ a b (p+q) = χ a b p * χ a b q := by
  rw [χ,χ,χ,Prod.fst_add,Prod.snd_add,zpow_add₀ ha,zpow_add₀ hb]; ring

theorem chi_period (hn : 0 < n) (ha : Root n a) (hb : Root n b) : Repeats n (χ a b) := by
  intro p q
  change a^(p.1 + (n:ℤ)*q.1)*b^(p.2+(n:ℤ)*q.2) = _
  rw [ha.shift hn,hb.shift hn]
  rfl

theorem mod_mem (hn : 0 < n) (p : Pt) : modCell n p ∈ cell n := by
  have hh : 0 < (n:ℤ) := by omega
  exact mem_product.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ hh.ne',Int.emod_lt_of_pos _ hh⟩,
    mem_Ico.mpr ⟨Int.emod_nonneg _ hh.ne',Int.emod_lt_of_pos _ hh⟩⟩

theorem mod_id {p : Pt} (h : p ∈ cell n) : modCell n p = p := by
  simp only [cell,band,mem_product,mem_Ico] at h
  exact Prod.ext (Int.emod_eq_of_lt h.1.1 h.1.2) (Int.emod_eq_of_lt h.2.1 h.2.2)

theorem mod_add (n : ℕ) (p q : Pt) : modCell n (modCell n p+q) = modCell n (p+q) :=
  Prod.ext (Int.emod_add_emod ..) (Int.emod_add_emod ..)

theorem Repeats.mod (h : Repeats n f) (p : Pt) : f (modCell n p) = f p := by
  have hx := (h (modCell n p) (p.1/n,p.2/n)).symm
  rwa [show modCell n p + n • (p.1/n,p.2/n) = p from
    Prod.ext (Int.emod_add_mul_ediv ..) (Int.emod_add_mul_ediv ..)] at hx

theorem total_shift (hn : 0 < n) (hf : Repeats n f) (d : Pt) :
    ∑ p ∈ cell n, f (p+d) = ∑ p ∈ cell n, f p := by
  refine sum_bij' (fun p _ => modCell n (p+d)) (fun p _ => modCell n (p+ -d))
    (fun _ _ => mod_mem hn _) (fun _ _ => mod_mem hn _) ?_ ?_ (fun _ _ => (hf.mod _).symm)
  · intro p hp; rw [mod_add,add_neg_cancel_right,mod_id hp]
  · intro p hp; rw [mod_add,neg_add_cancel_right,mod_id hp]

theorem coeff_shift (hn : 0 < n) (ha : Root n a) (hb : Root n b) (hf : Repeats n f) (d : Pt) :
    coeff n a b (fun p => f (p+d)) = χ a b (-d) * coeff n a b f := by
  have hh : Repeats n (fun p => χ a b p * f p) :=
    fun p q => by dsimp only; rw [chi_period hn ha hb p q,hf p q]
  rw [coeff,coeff,← total_shift hn hh d,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [← mul_assoc,← chi_add (ha.nz hn) (hb.nz hn),← add_assoc,neg_add_cancel_comm]

theorem coeff_sub (n : ℕ) (a b : ℂ) (f g : Array2) :
    coeff n a b (fun x => f x-g x) = coeff n a b f-coeff n a b g := by
  simp only [coeff,mul_sub,sum_sub_distrib]

theorem geometric {c : ℂ} (h : Root n c) (hne : c ≠ 1) : ∑ i ∈ range n, c^i = 0 := by
  apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hne)
  rw [mul_geom_sum,h,sub_self]

theorem orthogonal {z : ℂ} (hz : IsPrimitiveRoot z n) (hn : 0 < n)
    {x y : ℤ} (hx : x ∈ band n) (hy : y ∈ band n) :
    ∑ i ∈ range n, (z^i)^(x-y) = if x = y then (n:ℂ) else 0 := by
  by_cases he : x = y
  · simp [he]
  rw [if_neg he]
  have hpow (i : ℕ) : (z^i)^(x-y) = (z^(x-y))^i := by
    rw [← zpow_natCast,← zpow_mul,zpow_mul',zpow_natCast]
  simp_rw [hpow]
  apply geometric
  · rw [Root,← hpow,hz.pow_eq_one,one_zpow]
  · intro hc
    rw [hz.zpow_eq_one_iff_dvd] at hc
    have hl := mem_Ico.mp hx
    have hr := mem_Ico.mp hy
    have hlt : (x-y).natAbs < (n:ℤ).natAbs := by omega
    exact he (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hc hlt))

theorem invert1 (hn : 0 < n) (h : ℤ → ℂ) (hh : ∀ a, Root n a →
    ∑ x ∈ band n, a^x * h x = 0) {y} (hy : y ∈ band n) : h y = 0 := by
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z n := ⟨_,Complex.isPrimitiveRoot_exp n hn.ne'⟩
  have hr : Root n z := hz.pow_eq_one
  have hs : ∑ i ∈ range n, (z^i)^(-y) * ∑ x ∈ band n, (z^i)^x * h x = 0 := by
    exact sum_eq_zero fun i _ => by rw [hh _ (hr.power _),mul_zero]
  simp_rw [mul_sum] at hs
  rw [sum_comm] at hs
  have ht (x : ℤ) (hx : x ∈ band n) :
      ∑ i ∈ range n, (z^i)^(-y) * ((z^i)^x * h x) = (if x = y then (n:ℂ) else 0)*h x := by
    rw [← orthogonal hz hn hx hy,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc,← zpow_add₀ (pow_ne_zero i (hr.nz hn)),neg_add_eq_sub]
  rw [sum_congr rfl ht] at hs
  simpa [ite_mul,hy,hn.ne'] using hs

theorem separation (hn : 0 < n) (hf : Repeats n f)
    (hz : ∀ a b, Root n a → Root n b → coeff n a b f = 0) (p : Pt) : f p = 0 := by
  rw [← hf.mod p]
  obtain ⟨hx,hy⟩ := mem_product.mp (mod_mem hn p)
  refine invert1 hn (fun y => f ((modCell n p).1,y)) (fun b hb => ?_) hy
  apply invert1 hn (fun x => ∑ y ∈ band n, b^y*f (x,y)) _ hx
  intro a ha
  have he := hz a b ha hb
  rw [coeff,cell,sum_product] at he
  simpa only [χ,mul_sum,← mul_assoc] using he

end Broadcast.Spectrum
end
