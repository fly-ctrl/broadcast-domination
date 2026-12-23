import Broadcast.Exclusion
/-! For small numbers of odd prime divisors, bound the excluded
positions by a union, with the first primes giving the worst case. -/
open Finset
namespace Broadcast.Grid.Index.Avoid
variable {n p : ℕ} {s : Finset ℕ}

def rank : ℕ → ℕ
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 11
  | 5 => 13
  | 6 => 17
  | _ => 19

def floorProduct : ℕ → ℕ
  | 0 => 1
  | k+1 => rank (k+1)*floorProduct k

def worst (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (n+rank (k+1)-1)/rank (k+1) + worst n k

def few (k : ℕ) := if k≤2 then 3 else if k=3 then 5 else if k=4 then 15 else if k=5 then 30 else 60

theorem checked_ranks : ∀ k : Fin 8, 1 ≤ k.val → 0 < rank k.val ∧
    ((range (rank k.val)).filter fun p => Nat.Prime p ∧ p%2=1).card < k.val := by decide +kernel

theorem test_few : ∀ k : Fin 7, worst (few k.val) k.val < few k.val ∧
    (2*few k.val)^2 < max 38 (floorProduct k.val) := by decide +kernel

theorem top_rank (h : Primes (insert p s)) (he : ∀ x ∈ s, x<p) (hs : s.card+1 ≤ 7) :
    0 < rank (s.card+1) ∧ rank (s.card+1) ≤ p := by
  have hr := checked_ranks ⟨s.card+1,by omega⟩ (by simp)
  refine ⟨hr.1,?_⟩
  by_contra! hn
  have hsub : insert p s ⊆ (range (rank (s.card+1))).filter fun q => Nat.Prime q ∧ q%2=1 := by
    intro x hx
    obtain ⟨hp,ho⟩ := h x hx
    refine mem_filter.mpr ⟨mem_range.mpr ?_,hp,Nat.odd_iff.mp ho⟩
    rcases mem_insert.mp hx with rfl|hx
    · exact hn
    · exact (he x hx).trans hn
  have hu := card_le_card hsub
  rw [card_insert_of_notMem (fun hp => (he p hp).false)] at hu
  exact hr.2.not_ge hu

theorem floor_fact (h : Primes s) (hs : s.card ≤ 7) :
    floorProduct s.card ≤ ∏ p ∈ s, p := by
  induction s using Finset.induction_on_max with
  | empty => simp [floorProduct]
  | insert p s he ih =>
    have hn : p ∉ s := fun hx => (he p hx).false
    rw [card_insert_of_notMem hn] at hs
    rw [card_insert_of_notMem hn,floorProduct,prod_insert hn]
    exact Nat.mul_le_mul (top_rank h he hs).2 (ih h.old (by omega))

theorem ceil_le {p q : ℕ} (hp : 0 < p) (hq : p ≤ q) (n : ℕ) :
    (n+q-1)/q ≤ (n+p-1)/p := by
  by_cases hx : (n+q-1)/q=0
  · rw [hx]; exact Nat.zero_le _
  rw [Nat.le_div_iff_mul_le hp]
  have hh := Nat.div_mul_le_self (n+q-1) q
  generalize (n+q-1)/q = k at *
  have he := Nat.mul_le_mul_left (k-1) hq
  rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at he
  have h₁ : p ≤ k*p := by simpa using Nat.mul_le_mul_right p (show 1 ≤ k by omega)
  have h₂ : q ≤ k*q := by simpa using Nat.mul_le_mul_right q (show 1 ≤ k by omega)
  omega

theorem exclusions (a : ℤ) (n : ℕ) (h : Primes s) (hs : s.card ≤ 6) :
    ∑ p ∈ s, hits a p n ≤ worst n s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp [worst]
  | insert p s he ih =>
    have hn : p ∉ s := fun hx => (he p hx).false
    rw [card_insert_of_notMem hn] at hs
    obtain ⟨hl,hp⟩ := top_rank h he (by omega)
    rw [sum_insert hn,card_insert_of_notMem hn,worst]
    exact Nat.add_le_add ((ceiling h.top.2 a n).trans (ceil_le hl hp n)) (ih h.old (by omega))

theorem avoid_few (a : ℤ) (h : Primes s) (hs : s.card ≤ 6) :
    ∃ i < few s.card, Clear s (oddAt a i) := by
  by_contra! hh
  let n := few s.card
  have he (i : ℕ) (hi : i ∈ range n) : 1 ≤ ∑ p ∈ s, tick p (oddAt a i) := by
    have hb := hh i (mem_range.mp hi)
    unfold Clear at hb; push Not at hb
    obtain ⟨p,hp,hq⟩ := hb
    apply le_trans _ (single_le_sum (f:=fun p => tick p (oddAt a i)) (by intros; omega) hp)
    simp [tick,hq]
  have hu := sum_le_sum he
  rw [sum_const,smul_eq_mul,mul_one,card_range,sum_comm] at hu
  exact (test_few ⟨s.card,by omega⟩).1.not_ge (hu.trans (exclusions a n h hs))

end Broadcast.Grid.Index.Avoid
