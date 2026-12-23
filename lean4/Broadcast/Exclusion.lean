import Broadcast.DivisorCount
/-! Inclusion-exclusion on the odd prime factors. The error after
inserting a prime is the difference of two strictly bounded errors. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid.Index.Avoid

def Primes (s : Finset ℕ) := ∀ p ∈ s, Nat.Prime p ∧ Odd p
def Clear (s : Finset ℕ) (x : ℤ) := ∀ p ∈ s, ¬(p:ℤ) ∣ x
def kept (s : Finset ℕ) (a : ℤ) (d n : ℕ) :=
  ∑ i ∈ range n, if Clear s (oddAt a i) then tick d (oddAt a i) else 0
def proportion (s : Finset ℕ) := ∏ p ∈ s, (1-1/(p:ℝ))

variable {s : Finset ℕ} {p d n : ℕ}

theorem max_card (h : Primes s) (he : ∀ q ∈ s, q < p) (hp : Nat.Prime p) :
    s.card+2 ≤ p := by
  have hs : s ⊆ Icc 2 (p-1) := fun q hq =>
    mem_Icc.mpr ⟨(h q hq).1.two_le,by have := he q hq; omega⟩
  have hh := card_le_card hs
  rw [Nat.card_Icc] at hh
  have := hp.two_le; omega

theorem Primes.old (h : Primes (insert p s)) : Primes s :=
  fun q hq => h q (mem_insert_of_mem hq)

theorem Primes.top (h : Primes (insert p s)) : Nat.Prime p ∧ Odd p := h p (mem_insert_self ..)

theorem lower (h : Primes s) : 1 ≤ ((s.card:ℝ)+1)*proportion s := by
  induction s using Finset.induction_on_max with
  | empty => simp [proportion]
  | insert p s he ih =>
    have hp := h.top.1
    have hh := ih h.old
    have h₁ : (s.card:ℝ)+2 ≤ p := by exact_mod_cast max_card h.old he hp
    have h₂ : 0 < proportion s := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hh) (by positivity)
    have h₃ : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hn : p ∉ s := fun hx => (he p hx).false
    rw [card_insert_of_notMem hn,proportion,prod_insert hn,← proportion]
    push_cast
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hh h₃.le,mul_le_mul_of_nonneg_right h₁ h₂.le]

theorem recurrence (a : ℤ) (n : ℕ) (hc : Nat.Coprime d p) :
    kept (insert p s) a d n + kept s a (d*p) n = kept s a d n := by
  unfold kept
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have he : Clear (insert p s) (oddAt a i) ↔ ¬(p:ℤ) ∣ oddAt a i ∧ Clear s (oddAt a i) := by
    simp [Clear]
  have hf : ((d*p:ℕ):ℤ) ∣ oddAt a i ↔ (d:ℤ) ∣ oddAt a i ∧ (p:ℤ) ∣ oddAt a i := by
    rw [Int.natCast_dvd,Int.natCast_dvd,Int.natCast_dvd]
    exact ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
      fun hh => hc.mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
  simp only [he,tick,hf]
  split_ifs <;> first | rfl | omega | tauto

theorem bound (a : ℤ) (n : ℕ) (h : Primes s) (ho : Odd d)
    (hc : ∀ p ∈ s, Nat.Coprime d p) :
    |(kept s a d n:ℝ) - n/(d:ℝ)*proportion s| < 2^s.card := by
  induction s using Finset.induction_on_max generalizing d with
  | empty =>
    have he : kept ∅ a d n = hits a d n := by simp [kept,hits,Clear]
    rw [he,proportion,prod_empty,mul_one,card_empty,pow_zero]
    have hd : 0 < d := by rw [Nat.odd_iff] at ho; omega
    have hh : (0:ℝ) < d := by positivity
    obtain ⟨hl,hu⟩ := error ho a n
    have hl' : (n:ℝ)-d < hits a d n*(d:ℝ) := by exact_mod_cast hl
    have hu' : hits a d n*(d:ℝ) < (n:ℝ)+d := by exact_mod_cast hu
    rw [abs_lt]; constructor <;> field_simp <;> linarith
  | insert p s he ih =>
    have hi := h.top
    have hn : p ∉ s := fun hx => (he p hx).false
    have h₁ := ih h.old ho (fun q hq => hc q (mem_insert_of_mem hq))
    have h₂ := ih h.old (ho.mul hi.2) (fun q hq =>
      (hc q (mem_insert_of_mem hq)).mul_left
        ((Nat.coprime_primes hi.1 (h.old q hq).1).mpr (he q hq).ne'))
    have hr : (kept (insert p s) a d n:ℝ) + kept s a (d*p) n = kept s a d n := by
      exact_mod_cast recurrence a n (s:=s) (hc p (mem_insert_self ..))
    rw [card_insert_of_notMem hn,proportion,prod_insert hn,← proportion,pow_succ,
      show (n:ℝ)/d*((1-1/(p:ℝ))*proportion s)=n/(d:ℝ)*proportion s-n/((d*p:ℕ):ℝ)*proportion s
        by push_cast; rw [div_mul_eq_div_div]; ring]
    rw [abs_lt] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂,hr]

def many (k : ℕ) := (k+1)*2^k

theorem avoid (a : ℤ) (h : Primes s) :
    ∃ i < many s.card, Clear s (oddAt a i) := by
  let n := many s.card
  have hb := bound a n h (by decide : Odd 1) (fun p _ => Nat.coprime_one_left p)
  rw [abs_lt,Nat.cast_one,div_one] at hb
  have he : (2:ℝ)^s.card ≤ n*proportion s := by
    dsimp [n,many]; push_cast
    linarith only [mul_le_mul_of_nonneg_left (lower h) (by positivity : (0:ℝ) ≤ 2^s.card)]
  by_contra! hn
  have hh : kept s a 1 n = 0 := by
    apply sum_eq_zero
    intro i hi
    exact if_neg (hn i (mem_range.mp hi))
  rw [hh,Nat.cast_zero] at hb
  linarith

end Broadcast.Grid.Index.Avoid
end
