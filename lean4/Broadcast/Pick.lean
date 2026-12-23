import Broadcast.Live
/-! The least remaining set bit is a genuine candidate.
Enumeration removes it whether the branch takes it or not. -/
namespace Broadcast.Quarter
open Packed Finset

theorem lowest_spec {n : ℕ} (h : n≠0) :
    ∃ i : ℕ, lowest n=2^i ∧ n.testBit i=true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    change ∃ i, n ^^^ (n &&& (n-1)) = 2^i ∧ n.testBit i = true
    by_cases hn : n%2=1
    · refine ⟨0,?_,by simp [Nat.testBit_zero,hn]⟩
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow]
      cases i with
      | zero => simp [Nat.testBit_zero,hn,show (n-1)%2=0 by omega]
      | succ i =>
        rw [Nat.testBit_succ,Nat.testBit_succ,show (n-1)/2=n/2 by omega]
        cases (n/2).testBit i <;> simp
    obtain ⟨i,hi,he⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨i+1,?_,by rwa [Nat.testBit_succ]⟩
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow]
    cases j with
    | zero => simp [Nat.testBit_zero,hn]
    | succ j =>
      rw [Nat.testBit_succ,Nat.testBit_succ,show (n-1)/2=n/2-1 by omega]
      have hy := congrArg (fun a => Nat.testBit a j) hi
      change ((n/2) ^^^ ((n/2) &&& (n/2-1))).testBit j=(2^i).testBit j at hy
      rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow] at hy
      simpa using hy

theorem lowest_cell {n : ℕ} (hn : n ≼ₘ board) (h : n≠0) :
    ∃ i∈cells n, lowest n=atom i := by
  obtain ⟨j,hj,hb⟩ := lowest_spec h
  obtain ⟨i,_,rfl⟩ := (selected_bit _ _).mp ((board_eq ▸ hn : n ≼ₘ selectCells field) j hb)
  exact ⟨i,(cell_test hn).mpr hb,hj.trans (atom_bit i).symm⟩

theorem cut_below {u i : ℕ} (h : u.testBit i=true) : (u ^^^ 2^i) ≼ₘ u := by
  intro j hj
  by_cases he : i=j
  · exact he ▸ h
  · simpa [Nat.testBit_xor,Nat.testBit_two_pow,he] using hj

theorem cut_mem {u j i : ℕ} (hne : i≠j) :
    (u ^^^ 2^i).testBit j=u.testBit j := by
  simp [Nat.testBit_xor,hne]

theorem cut_apart {u i : ℕ} (h : u.testBit i=true) : (u ^^^ 2^i).testBit i=false := by
  simp [Nat.testBit_xor,h]

theorem cut_sep {a u i : ℕ} (h : u.testBit i=true) (hs : a &&& u = 0) :
    a &&& (u ^^^ 2^i) = 0 := by
  rw [Nat.and_comm]
  exact disjoint_mono (cut_below h) ((Nat.and_comm _ _).trans hs)

variable {a u t h j : ℕ}
theorem Live.take (l : Live t a u h)
    (hj : j∈cells u) (hb : t.testBit (11*j)=true) :
    Live t (a ||| atom j) (u ^^^ atom j) (retain h (atom j) true) := by
  have he := (cell_test l.free).mp hj
  have hh := retain_ok (cells_sub _ hj) l.grant
  rw [hb] at hh
  rw [atom_bit] at hh ⊢
  refine ⟨l.inside.add_one hb,(cut_below he).trans l.free,?_,?_,hh⟩
  · intro i hi
    have hf := l.cover i hi
    by_cases he : 11*j=i
    · simp [he]
    · rw [Nat.testBit_or,cut_mem he,Nat.testBit_or]
      simp [Nat.testBit_or,he] at hf ⊢
      exact hf
  · have hx : 2^(11*j) &&& (u ^^^ 2^(11*j)) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and,Nat.testBit_two_pow]
      by_cases hh : 11*j=i
      · subst i; simp [cut_apart he]
      · simp [hh]
    rw [Nat.and_or_distrib_right,cut_sep he l.separate,hx];rfl

theorem Live.pass (l : Live t a u h) (hj : j∈cells u) (hb : t.testBit (11*j)=false) :
    Live t a (u ^^^ atom j) (retain h (atom j) false) := by
  have he := (cell_test l.free).mp hj
  have hh := retain_ok (cells_sub _ hj) l.grant
  rw [hb] at hh
  rw [atom_bit] at hh ⊢
  refine ⟨l.inside,(cut_below he).trans l.free,?_,cut_sep he l.separate,hh⟩
  intro i hi
  have hn : 11*j ≠ i := by rintro rfl;simp [hb] at hi
  rw [Nat.testBit_or,cut_mem hn,← Nat.testBit_or]
  exact l.cover i hi

end Broadcast.Quarter
