import Broadcast.Packed
import Broadcast.Base
/-! Exact arithmetic in base 2048. All deductions about a natural
number denoting several positions are made via the individual digits. -/
namespace Broadcast.Quarter
open Finset Packed

def lane (a i : ℕ) := a / 2048^i % 2048
theorem lane_lt (a i : ℕ) : lane a i < 2048 := Nat.mod_lt _ (by decide)

@[simp] theorem lane_zero (i : ℕ) : lane 0 i=0 := by simp [lane]
theorem lane_decode (a n : ℕ) :
    (∑ i ∈ range n, lane a i * 2048^i) + (a / 2048^n)*2048^n = a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_assoc,pow_succ,← Nat.div_div_eq_div_mul,←mul_assoc,
      mul_right_comm (a / 2048^n / 2048),←add_mul]
    unfold lane at *
    rwa [mul_comm (a / 2048^n / 2048),Nat.mod_add_div]

theorem lane_sum (a n : ℕ) (h : a < 2048^n) :
    ∑ i ∈ range n, lane a i * 2048^i = a := by
  simpa only [Nat.div_eq_of_lt h,zero_mul,add_zero] using lane_decode a n

theorem lane_le {a b : ℕ} (h : ∀ i, lane a i ≤ lane b i) : a ≤ b := by
  have hb : b < 2048^(a+b+1) := by
    have : a+b+1 < 2^(a+b+1) := Nat.lt_two_pow_self
    exact lt_of_lt_of_le (by omega : b < 2^(a+b+1)) (Nat.pow_le_pow_left (by decide) _)
  have ha : a < 2048^(a+b+1) := by
    have : a+b+1 < 2^(a+b+1) := Nat.lt_two_pow_self
    exact lt_of_lt_of_le (by omega : a < 2^(a+b+1)) (Nat.pow_le_pow_left (by decide) _)
  calc
    a = ∑ i ∈ range (a+b+1), lane a i * 2048^i := (lane_sum _ _ ha).symm
    _ ≤ ∑ i ∈ range (a+b+1), lane b i * 2048^i :=
      sum_le_sum fun i _ => Nat.mul_le_mul_right _ (h i)
    _ = b := lane_sum _ _ hb

theorem lane_ext {a b : ℕ} (h : ∀ i, lane a i=lane b i) : a=b :=
  le_antisymm (lane_le (fun i => (h i).le)) (lane_le (fun i => (h i).ge))

theorem lane_add {a b : ℕ} (h : ∀ i, lane a i+lane b i<2048) (i : ℕ) :
    lane (a+b) i=lane a i+lane b i := by
  have e : (a+b)/2048^i=a/2048^i+b/2048^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [pow_succ,← Nat.div_div_eq_div_mul,ih]
      exact Nat.add_div_eq_of_add_mod_lt (h i)
  unfold lane at h ⊢
  rw [e,Nat.add_mod,Nat.mod_eq_of_lt (h i)]

theorem lane_sub {a b : ℕ} (h : ∀ i, lane b i ≤ lane a i) (i : ℕ) :
    lane (a-b) i=lane a i-lane b i := by
  have hab := lane_le h
  have e : (a-b)/2048^i+b/2048^i=a/2048^i := by
    induction i with
    | zero => simp;omega
    | succ i ih =>
      simp only [pow_succ,← Nat.div_div_eq_div_mul]
      have hi := h i
      unfold lane at hi
      omega
  have hi := h i
  unfold lane at hi ⊢
  omega

theorem lane_mul {a k : ℕ} (h : ∀ i, k * lane a i<2048) (i : ℕ) :
    lane (k*a) i=k*lane a i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    simp only [Nat.succ_mul] at h ⊢
    have hl := ih (fun i => by have := h i; omega) i
    rw [lane_add (by intro i;rw [ih fun j => by have := h j; omega];exact h i),hl]

theorem lane_total {α : Type*} (L : Finset α) (f : α → ℕ)
    (h : ∀ i, ∑ j ∈ L, lane (f j) i < 2048) (i : ℕ) :
    lane (∑ j ∈ L, f j) i=∑ j ∈ L, lane (f j) i := by
  classical
  induction L using Finset.induction_on generalizing i with
  | empty => simp
  | @insert a L ha ih =>
    simp only [sum_insert ha] at h ⊢
    have hf (k : ℕ) : ∑ j ∈ L, lane (f j) k < 2048 := by have := h k;omega
    rw [lane_add (by intro k;rw [ih hf];exact h k),ih hf]

theorem lane_bits (a i j : ℕ) :
    (lane a i).testBit j=(decide (j<11) && a.testBit (11*i+j)) := by
  have e : lane a i=(a >>> (11*i)) % 2^11 := by
    rw [lane,Nat.shiftRight_eq_div_pow,pow_mul]
    rfl
  rw [e,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem lane_and (a b i : ℕ) : lane (a &&& b) i=lane a i &&& lane b i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane_bits,Nat.testBit_and]
  cases decide (j<11) <;> simp

theorem lane_or (a b i : ℕ) : lane (a ||| b) i=lane a i ||| lane b i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane_bits,Nat.testBit_or]
  cases decide (j<11) <;> simp

theorem lane_below {a b : ℕ} (h : a ≼ₘ b) (i : ℕ) : lane a i ≼ₘ lane b i := by
  rw [sub_iff,← lane_and,sub_iff.mp h]

theorem lane_shift (a i k : ℕ) : lane (a >>> (11*k)) i=lane a (k+i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [lane_bits,lane_bits,Nat.testBit_shiftRight,mul_add,add_assoc]

theorem lane_down (a i k : ℕ) (hk : k ≤ 11) :
    (lane (a >>> k) i &&& (2^(11-k)-1)) = lane a i >>> k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_shiftRight,lane_bits,lane_bits,Nat.testBit_shiftRight,
      show k+(11*i+j) = 11*i+(k+j) by omega]
  by_cases h : j<11-k
  · simp [h,show j<11 by omega,show k+j<11 by omega,Nat.testBit_two_pow_sub_one]
  · simp [h,show ¬k+j<11 by omega,Nat.testBit_two_pow_sub_one]

theorem lane_trim {a b : ℕ} {k : ℕ} (hk : k ≤ 11)
    (h : ∀ i, lane b i < 2^(11-k)) (i : ℕ) :
    lane ((a >>> k) &&& b) i = (lane a i >>> k) &&& lane b i := by
  rw [lane_and,← lane_down _ _ _ hk,Nat.and_assoc,
    Nat.and_comm (2^(11-k)-1) (lane b i),Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (h i)]

end Broadcast.Quarter
