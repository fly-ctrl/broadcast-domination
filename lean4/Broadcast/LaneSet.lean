import Broadcast.Lane
import Broadcast.QuarterCalc
/-! Digits representing binary cell selections, and sums over
selected positions. This file is independent of the search path. -/
namespace Broadcast.Quarter
open Finset Packed

def atom (i : ℕ) := 2048^i
theorem atom_bit (i : ℕ) : atom i=2^(11*i) := by rw [pow_mul];rfl
theorem atom_pos (i : ℕ) : 0<atom i := by unfold atom;positivity

theorem lane_atom (i j : ℕ) : lane (atom i) j = if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst i
    rw [lane,atom,Nat.div_self (by positivity),if_pos rfl]
  rw [if_neg h]
  rcases lt_or_gt_of_ne h with h|h
  · rw [lane,atom,Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]
  · have : 2048^j * 2048 ∣ 2048^i := by
      rw [←pow_succ]; exact pow_dvd_pow _ h
    rw [lane,atom,← Nat.mod_mul_right_div_self,Nat.mod_eq_zero_of_dvd this,Nat.zero_div]

theorem lane_single {x : ℕ} (hx : x<2048) (i j : ℕ) :
    lane (x*atom i) j = if i=j then x else 0 := by
  have h (k : ℕ) : x * lane (atom i) k < 2048 := by rw [lane_atom];split <;> simp [hx]
  rw [lane_mul h,lane_atom];split <;> simp

theorem lane_encode (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ i ∈ s, f i < 2048)
    (j : ℕ) : lane (∑ i ∈ s, f i*atom i) j = if j∈s then f j else 0 := by
  have he (k : ℕ) : ∑ i ∈ s, lane (f i*atom i) k = if k∈s then f k else 0 := by
    rw [sum_congr rfl (fun i hi => lane_single (h i hi) i k),sum_ite_eq']
  rw [lane_total s (fun i => f i * atom i) (by intro k;rw [he];split;exact h _ ‹_›;decide),he]

def selectCells (s : Finset ℕ) := ∑ i ∈ s, atom i
theorem lane_select (s : Finset ℕ) (i : ℕ) :
    lane (selectCells s) i = if i∈s then 1 else 0 := by
  simpa [selectCells] using lane_encode s (fun _ => 1) (by intros;decide) i

theorem bit_at (a i : ℕ) : a.testBit (11*i)=(lane a i).testBit 0 := by
  rw [lane_bits];simp

theorem lane_in {a : ℕ} {s : Finset ℕ} (ha : a ≼ₘ selectCells s) (i : ℕ) :
    lane a i ≤ if i∈s then 1 else 0 := by rw [← lane_select]; exact (lane_below ha i).le

theorem binary_bit {a : ℕ} {s : Finset ℕ} (ha : a ≼ₘ selectCells s) (i : ℕ) :
    a.testBit (11*i) = true ↔ lane a i=1 := by
  rw [bit_at]
  have h := lane_in ha i
  have : lane a i=0 ∨ lane a i=1 := by split at h <;> omega
  rcases this with h|h <;> rw [h] <;> decide

theorem selected_bit (s : Finset ℕ) (n : ℕ) :
    (selectCells s).testBit n = true ↔ ∃ i∈s, n=11*i := by
  constructor
  · intro hn
    let i := n/11
    let j := n%11
    have hnj : n = 11*i+j := by unfold i j;omega
    have h : (lane (selectCells s) i).testBit j = true := by
      rw [lane_bits,← hnj,hn];simp [j];omega
    rw [lane_select] at h
    split at h
    · have he : j=0 := by
        have hh := Nat.testBit_two_pow (n:=0) (m:=j)
        rw [pow_zero,h] at hh
        exact (of_decide_eq_true hh.symm).symm
      exact ⟨i,‹_›,by omega⟩
    · simp at h
  · rintro ⟨i,hi,rfl⟩;simp [bit_at,lane_select,hi]

theorem select_sub {s t : Finset ℕ} (h : s ⊆ t) :
    selectCells s ≼ₘ selectCells t := by
  intro k hk
  obtain ⟨i,hi,rfl⟩ := (selected_bit _ _).mp hk
  exact (selected_bit _ _).mpr ⟨i,h hi,rfl⟩

theorem lane_count {m : ℕ} {s : Finset ℕ} (h : ∀ i, i∉s → lane m i=0)
    (hc : ∑ i∈s, lane m i < 2047) : count m = ∑ i∈s, lane m i := by
  have he : (∑ i∈s, lane m i*atom i) = m := by
    apply lane_ext
    intro j
    rw [lane_encode s _ (fun i _ => lane_lt _ _)]
    split
    · rfl
    · exact (h _ ‹_›).symm
  have hh : (∑ i∈s, lane m i * atom i) ≡ ∑ i∈s, lane m i [MOD 2047] := by
    have h1 (i : ℕ) : atom i ≡ 1 [MOD 2047] := by
      simpa [atom] using (Nat.ModEq.pow i (by decide : 2048 ≡ 1 [MOD 2047]))
    clear h he hc
    induction s using Finset.induction_on with
    | empty => simp;exact .refl _
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi]
      simpa only [mul_one] using ((h1 i).mul_left (lane m i)).add ih
  rw [he] at hh
  exact Eq.trans hh (Nat.mod_eq_of_lt hc)

theorem count_select (s : Finset ℕ) (h : s.card < 2047) :
    count (selectCells s) = s.card := by
  have hm : ∑ i ∈ s, lane (selectCells s) i = s.card := by
    rw [sum_congr rfl (fun i hi => (lane_select s i).trans (if_pos hi))]
    simp
  exact (lane_count (s:=s) (by intros;rw [lane_select,if_neg ‹_›]) (hm.trans_lt h)).trans hm

end Broadcast.Quarter
