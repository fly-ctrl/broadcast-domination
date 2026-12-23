import Broadcast.Unbalanced
import Mathlib.Data.ZMod.Units

/-! Passing to a common primitive root converts our Laurent polynomial
to a rational polynomial. Its vanishing persists under all unit powers. -/
open Polynomial Finset
noncomputable section
namespace Broadcast.Spectrum

variable {n m k i j t : ℕ} {a b : ℂ}
def ζ (m : ℕ) := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / m)
theorem primitive (hn : 0 < n) : IsPrimitiveRoot (ζ n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

theorem Root.rem (h : Root n a) (hn : 0 < n) (i : ℕ) : a^(i%n) = a^i := by
  have he := h.mod hn i
  rw [← Int.natCast_emod,zpow_natCast,zpow_natCast] at he
  exact he

theorem Root.modEq (h : Root n a) (hn : 0 < n) (he : i ≡ j [MOD n]) : a^i = a^j :=
  (h.rem hn i).symm.trans ((congrArg (a^·) he).trans (h.rem hn j))

theorem Root.extend (h : Root n a) (hd : n ∣ m) : Root m a := by
  obtain ⟨i,rfl⟩ := hd
  rw [Root,pow_mul,show a^n = 1 from h,one_pow]

theorem Root.back (ha : Root n a) (hb : Root n b) (hk : k.Coprime n)
    (he : a^k = b^k) (hn : 0 < n) : a = b := by
  rw [← div_eq_one_iff_eq (hb.nz hn),← pow_eq_one_iff_of_coprime hk,div_pow,div_pow,he,
    show a^n=1 from ha,show b^n=1 from hb,div_self (pow_ne_zero k (hb.nz hn)),div_one]
  exact ⟨rfl,rfl⟩

def polyP (n t j : ℕ) : ℚ[X] := ∑ i ∈ rim t,
  (edge t i : ℚ[X]) * (X^j)^((i % (n:ℤ)).toNat)

theorem eval_polyP (hn : 0 < n) (h : Root n a) (t j : ℕ) :
    aeval a (polyP n t j) = P t (a^j) := by
  simp only [polyP,map_sum,map_mul,map_natCast,map_pow,aeval_X,P,probe]
  refine sum_congr rfl fun i _ => ?_
  rw [← zpow_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),(h.power j).mod hn]

theorem conjugate (hn : 0 < n) (hk : k.Coprime n) (ha : Root n a) (hb : Root n b)
    (he : P t a = P t b) : P t (a^k) = P t (b^k) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hz := primitive hn
  have hx := hz.pow_of_coprime k hk
  obtain ⟨i,_,rfl⟩ := hz.eq_pow_of_pow_eq_one ha
  obtain ⟨j,_,rfl⟩ := hz.eq_pow_of_pow_eq_one hb
  have hd : minpoly ℚ (ζ n) ∣ polyP n t i - polyP n t j := by
    apply minpoly.dvd
    rw [map_sub,eval_polyP hn hz.pow_eq_one,eval_polyP hn hz.pow_eq_one,he,sub_self]
  have hc := cyclotomic.irreducible_rat hn
  rw [← hz.minpoly_eq_cyclotomic_of_irreducible hc,
    hx.minpoly_eq_cyclotomic_of_irreducible hc] at hd
  have h₁ : aeval ((ζ n)^k) (polyP n t i - polyP n t j) = 0 := by
    obtain ⟨f,hf⟩ := hd
    rw [hf,map_mul,minpoly.aeval,zero_mul]
  rw [map_sub,eval_polyP hn hx.pow_eq_one,eval_polyP hn hx.pow_eq_one,sub_eq_zero] at h₁
  rwa [← pow_mul (ζ n) i,← pow_mul (ζ n) j,pow_mul',pow_mul']

theorem lift_coprime (hn : 0 < n) (hd : m ∣ n) (hi : i.Coprime m) :
    ∃ k, k.Coprime n ∧ k ≡ i [MOD m] := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero m := ⟨(Nat.pos_of_dvd_of_pos hd hn).ne'⟩
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective hd (ZMod.unitOfCoprime i hi)
  refine ⟨u.val.val,ZMod.val_coe_unit_coprime u,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,← ZMod.coe_unitOfCoprime i hi,← hu,ZMod.unitsMap_val]
  exact (ZMod.cast_eq_val _).symm

theorem align (hn : 0 < n) (hd : m ∣ n) (ha : IsPrimitiveRoot a m) :
    ∃ k, k.Coprime n ∧ a^k = ζ m := by
  have hm := Nat.pos_of_dvd_of_pos hd hn
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨i,_,hi⟩ := ha.eq_pow_of_pow_eq_one (primitive hm).pow_eq_one
  have hc := (ha.pow_iff_coprime hm i).mp (hi.symm ▸ primitive hm)
  obtain ⟨k,hk,he⟩ := lift_coprime hn hd hc
  exact ⟨k,hk, (Root.modEq ha.pow_eq_one hm he).trans hi⟩

end Broadcast.Spectrum
end
