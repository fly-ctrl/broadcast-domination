import Broadcast.Mass
import Broadcast.Periods
import Mathlib.FieldTheory.Finite.Basic

/-! D. Dilation for integer-valued bounded arrays. The endomorphism
ring need not be commutative, but individual translated summands do
commute. The lift back from characteristic p uses a strict bound. -/
open Finset
noncomputable section
namespace Broadcast.Raw
open Grid

abbrev Image := Pt → ℤ
def radius (t : ℕ) := diamond 0 (t-1)
def kernel (t : ℕ) (x : Pt) : ℕ := power t 0 x
def sums (t n : ℕ) (f : Image) (x : Pt) :=
  ∑ v ∈ radius t, (kernel t v : ℤ)*f (x + n • v)
def Null (t : ℕ) (f : Image) := ∀ x, sums t 1 f x = 0

abbrev Op (p : ℕ) := Module.End (ZMod p) (Pt → ZMod p)

variable {p : ℕ}
def term (p : ℕ) (m : ZMod p) (v : Pt) : Op p where
  toFun g x := m*g (x+v)
  map_add' g h := by ext x; simp [mul_add]
  map_smul' a g := by ext x; simp [mul_left_comm]

theorem term_commute (a b : ZMod p) (u v : Pt) : Commute (term p a u) (term p b v) := by
  apply LinearMap.ext
  intro g
  ext x
  change a * (b * g (x+u+v)) = b * (a * g (x+v+u))
  rw [add_right_comm,mul_left_comm]

theorem term_power (m : ZMod p) (v : Pt) (n : ℕ) :
    (term p m v)^n = term p (m^n) (n • v) := by
  induction n with
  | zero =>
    ext g x
    change g x = m^0 * g (x+(0:ℕ) • v)
    simp
  | succ n ih =>
    rw [pow_succ,ih,pow_succ,add_smul,one_smul]
    apply LinearMap.ext
    intro g
    ext x
    change m^n * (m * g (x+n • v+v)) = m^n*m * g (x+(n • v+v))
    rw [mul_assoc,add_assoc]

def expand (p t n : ℕ) (S : Finset Pt) : Op p :=
  ∑ v ∈ S, term p (kernel t v) (n • v)

theorem expand_power (hp : p.Prime) (t n : ℕ) (S : Finset Pt) :
    (expand p t n S)^p = expand p t (p*n) S := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP (Op p) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) (Op p)) p hp.ne_zero
  unfold expand
  induction S using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | @insert v S hv ih =>
    rw [sum_insert hv,sum_insert hv,add_pow_char_of_commute p
      (Commute.sum_right _ _ _ (fun _ _ => term_commute ..)),ih,
      term_power,ZMod.pow_card,mul_smul]

def reduce (p : ℕ) (f : Image) : Pt → ZMod p := fun x => (f x : ZMod p)

theorem expand_read (p t n : ℕ) (f : Image) (x : Pt) :
    expand p t n (radius t) (reduce p f) x = (sums t n f x : ZMod p) := by
  rw [expand,LinearMap.sum_apply,Finset.sum_apply,sums]
  push_cast
  rfl

theorem fresh (hp : p.Prime) {t n : ℕ} {f : Image} (h : ∀ x, sums t n f x = 0)
    (x : Pt) : (p:ℤ) ∣ sums t (p*n) f x := by
  have he : expand p t n (radius t) (reduce p f) = 0 := by
    ext u; simp [expand_read,h]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← expand_read,← expand_power hp]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hh (l : ℕ) : ((expand p t n (radius t))^(l+1)) (reduce p f) = 0 := by
    rw [pow_succ,Module.End.mul_apply,he,map_zero]
  rw [show (expand p t n (radius t))^p = (expand p t n (radius t))^(k+1) from
      congrArg (fun j => expand p t n (radius t) ^ j) hk,hh]
  rfl

theorem bounded {B t : ℕ} {f : Image} (hf : ∀ x, (f x).natAbs ≤ B) (n : ℕ) (x : Pt) :
    (sums t n f x).natAbs ≤ ∑ v ∈ radius t, kernel t v * B := by
  apply (Int.natAbs_sum_le ..).trans
  apply sum_le_sum
  intro v _
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (hf _)

theorem dilation {B t : ℕ} {f : Image} (hf : ∀ x, (f x).natAbs ≤ B)
    (h : Null t f) {n : ℕ} (hn : 0 < n)
    (hc : n.Coprime (∑ v ∈ radius t, kernel t v * B).factorial) :
    ∀ x, sums t n f x = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · subst n; exact h
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd he
    have hp := hq.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd hc)
    have hb : (∑ v ∈ radius t, kernel t v * B) < q :=
      lt_of_not_ge fun hh => hp (Nat.dvd_factorial hq.pos hh)
    have hh := ih (n/q) (Nat.div_lt_self hn hq.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hn hd) hq.pos) (hc.of_dvd_left (Nat.div_dvd_of_dvd hd))
    intro x
    have hq' := fresh hq hh x
    rw [Nat.mul_div_cancel' hd] at hq'
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hq' ((bounded hf n x).trans_lt hb)

end Broadcast.Raw
end
