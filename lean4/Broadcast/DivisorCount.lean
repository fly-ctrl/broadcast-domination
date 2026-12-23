import Broadcast.Rounding
/-! A one-divisor count on blocks of odd integers, including
negative starts. No number-theoretic asymptotic estimates. -/
open Finset
namespace Broadcast.Grid.Index.Avoid
variable {d n : ℕ}

def tick (d : ℕ) (x : ℤ) : ℕ := if (d:ℤ) ∣ x then 1 else 0
def oddAt (a : ℤ) (i : ℕ) := 2*(a+i)+1
def hits (a : ℤ) (d n : ℕ) := ∑ i ∈ range n, tick d (oddAt a i)

theorem tick_eq (hd : 0 < d) (x : ℤ) :
    (tick d x:ℤ) = x/d - (x-1)/d := by
  have hp : (0:ℤ) < d := by omega
  have h₁ := Int.ediv_mul_le x hp.ne'
  have h₂ := Int.lt_ediv_add_one_mul_self x hp
  unfold tick
  split
  next h =>
    have he : x/(d:ℤ)*d=x := Int.ediv_mul_cancel h
    have he' : (x-1)/(d:ℤ)=x/d-1 := by
      rw [Int.ediv_eq_iff_of_pos hp,sub_mul,one_mul,he]; omega
    omega
  next h =>
    have hn : x/(d:ℤ)*d ≠ x := fun he => h ⟨x/d,by rw [mul_comm,he]⟩
    rw [add_mul,one_mul] at h₂
    have he : (x-1)/(d:ℤ)=x/d := (Int.ediv_eq_iff_of_pos hp).mpr ⟨by omega,by omega⟩
    omega

theorem ticks (hd : 0 < d) (a : ℤ) (n : ℕ) :
    ((∑ i ∈ range n, tick d (a+i):ℕ):ℤ) = (a+n-1)/d - (a-1)/d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_add,ih,tick_eq hd,Nat.cast_succ,
      show a+((n:ℤ)+1)-1=a+n by ring]; ring

theorem odd_shift (ho : Odd d) (a : ℤ) (i : ℕ) :
    tick d (oddAt a i) = tick d (a+((d:ℤ)+1)/2+i) := by
  have hx : Nat.Coprime d 2 := Nat.coprime_two_right.mpr ho
  have hc : IsCoprime (d:ℤ) 2 := by simpa using hx.isCoprime
  have he : 2*(a+((d:ℤ)+1)/2+i)=oddAt a i+d := by
    rw [Nat.odd_iff] at ho; unfold oddAt; omega
  have hf : (d:ℤ) ∣ oddAt a i ↔ (d:ℤ) ∣ (a+((d:ℤ)+1)/2+i) := by
    constructor
    · intro h
      apply hc.dvd_of_dvd_mul_left
      rw [he]; exact dvd_add h (dvd_refl _)
    · intro h
      have hz : (d:ℤ) ∣ oddAt a i+d := by rw [← he]; exact dvd_mul_of_dvd_right h _
      simpa using dvd_sub hz (dvd_refl (d:ℤ))
  simp only [tick,hf]

theorem error (ho : Odd d) (a : ℤ) (n : ℕ) :
    ((n:ℤ)-d < hits a d n*(d:ℤ)) ∧ hits a d n*(d:ℤ) < (n:ℤ)+d := by
  have hp : 0 < d := by rw [Nat.odd_iff] at ho; omega
  have hd : (0:ℤ) < d := by omega
  unfold hits
  simp_rw [odd_shift ho]
  rw [ticks hp,sub_mul]
  generalize a+((d:ℤ)+1)/2 = x
  have ha := Int.ediv_mul_le (x+n-1) hd.ne'
  have hb := Int.ediv_mul_le (x-1) hd.ne'
  have hc := Int.lt_ediv_add_one_mul_self (x+n-1) hd
  have he := Int.lt_ediv_add_one_mul_self (x-1) hd
  constructor <;> linarith

theorem ceiling (ho : Odd d) (a : ℤ) (n : ℕ) : hits a d n ≤ (n+d-1)/d := by
  have ha := (error ho a n).2
  have hp : 0 < d := by rw [Nat.odd_iff] at ho; omega
  apply (Nat.le_div_iff_mul_le hp).mpr
  have hh : hits a d n*d < n+d := by exact_mod_cast ha
  omega

end Broadcast.Grid.Index.Avoid
