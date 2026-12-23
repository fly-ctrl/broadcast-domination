import Broadcast.OddPrimes
/-! A sufficient near-coprime choice for every denominator m ≥ 38. -/
open Finset
namespace Broadcast.Grid.Index.Avoid
variable {s : Finset ℕ} {m : ℕ}

theorem growth (k : ℕ) (hk : 7 ≤ k) : (2*many (k+1))^2 ≤ 9*(2*many k)^2 := by
  have he : many (k+1) ≤ 3*many k := by
    unfold many; rw [pow_succ]
    nlinarith only [Nat.mul_le_mul_right (2^k) hk,show 0 ≤ 2^k from Nat.zero_le _]
  linarith only [Nat.pow_le_pow_left he 2]

theorem large (h : Primes s) (hs : 7 ≤ s.card) :
    (2*many s.card)^2 < ∏ p ∈ s, p := by
  induction s using Finset.induction_on_max with
  | empty => simp at hs
  | insert p s he ih =>
    have hn : p ∉ s := fun hp => (he p hp).false
    by_cases hl : (insert p s).card = 7
    · apply lt_of_lt_of_le _ (floor_fact h hl.le)
      rw [hl]; decide
    rw [card_insert_of_notMem hn] at hs hl ⊢
    have hh : 7 ≤ s.card := by omega
    have hp : 9 ≤ p := by have := max_card h.old he h.top.1; omega
    rw [prod_insert hn]
    exact (growth _ hh).trans_lt ((Nat.mul_lt_mul_of_pos_left (ih h.old hh)
      (by decide : 0 < 9)).trans_le (Nat.mul_le_mul_right _ hp))

def factors (m : ℕ) := m.primeFactors.erase 2

theorem factors_prime (m : ℕ) : Primes (factors m) := by
  intro p hp
  obtain ⟨hn,hf⟩ := mem_erase.mp hp
  have hu := Nat.prime_of_mem_primeFactors hf
  exact ⟨hu,hu.odd_of_ne_two hn⟩

theorem prod_le (hm : 0 < m) : (∏ p ∈ factors m, p) ≤ m := by
  apply Nat.le_of_dvd hm
  apply dvd_trans _ (Nat.prod_primeFactors_dvd m)
  exact Finset.prod_dvd_prod_of_subset _ _ _ (erase_subset ..)

theorem odd_coprime (hm : 0 < m) (a : ℤ) (i : ℕ) (h : Clear (factors m) (oddAt a i)) :
    Int.gcd (oddAt a i) m=1 := by
  rw [Int.gcd_eq_natAbs,Int.natAbs_natCast]
  apply Nat.coprime_of_dvd'
  intro p hp hd hq
  have hx : (p:ℤ) ∣ oddAt a i := Int.natCast_dvd.mpr hd
  by_cases he : p=2
  · subst p; unfold oddAt at hx; omega
  exact False.elim (h p (mem_erase.mpr ⟨he,Nat.mem_primeFactors.mpr ⟨hp,hq,hm.ne'⟩⟩) hx)

theorem interval_length (hm : 38 ≤ m) :
    ∃ n : ℕ, (2*n)^2 < m ∧ ∀ a : ℤ, ∃ i < n, Int.gcd (oddAt a i) m=1 := by
  let s := factors m
  have h := factors_prime m
  have hp := prod_le (m:=m) (by omega)
  by_cases hs : s.card ≤ 6
  · have hu := floor_fact h (by change s.card ≤ 7; omega)
    refine ⟨few s.card,lt_of_lt_of_le (test_few ⟨s.card,by omega⟩).2
      (max_le hm (hu.trans hp)),?_⟩
    intro a
    obtain ⟨i,hi,hh⟩ := avoid_few a h hs
    exact ⟨i,hi,odd_coprime (by omega) a i hh⟩
  · refine ⟨many s.card,(large h (by change 7 ≤ s.card; omega)).trans_le hp,?_⟩
    intro a
    obtain ⟨i,hi,hh⟩ := avoid a h
    exact ⟨i,hi,odd_coprime (by omega) a i hh⟩

end Broadcast.Grid.Index.Avoid
namespace Broadcast.Grid.Index

theorem coprime_gap {m : ℤ} (hm : 38 ≤ m) (a : ℤ) :
    ∃ x : ℤ, Int.gcd x m=1 ∧ (a-2*x)^2 < m := by
  obtain ⟨n,hn,h⟩ := Avoid.interval_length (m:=m.toNat) (by omega)
  obtain ⟨i,hi,hx⟩ := h ((a-2*n+1)/4)
  rw [Int.toNat_of_nonneg (by omega)] at hx
  refine ⟨_,hx,?_⟩
  have he : (2*(n:ℤ))^2 < m := by
    have hh := Int.ofNat_lt.mpr hn
    simpa only [Int.natCast_pow,Int.natCast_mul,Nat.cast_ofNat,Int.toNat_of_nonneg (by omega : 0 ≤ m)] using hh
  apply lt_of_le_of_lt _ he
  rw [sq_le_sq,abs_of_nonneg (by positivity : (0:ℤ) ≤ 2*n),abs_le]
  unfold Avoid.oddAt
  omega

theorem Nearest.gap {a m x : ℤ} (h : Nearest a 2 m x) (hm : 38 ≤ m) : (a-2*x)^2 < m := by
  obtain ⟨y,hy,he⟩ := coprime_gap hm a
  exact (h.sq hy).trans_lt he

end Broadcast.Grid.Index
