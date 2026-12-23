import Broadcast.PortLaw
/-! We run the search against an arbitrary hypothetical violation.
If there is one, pruning and filtering must preserve it. -/
namespace Broadcast.Quarter
open Packed Finset

structure Violation (t x y : ℕ) : Prop where
  ok : Admissible t x y
  low : 32*(score t + count x + count y) + earned t y < 7905 + charged t x

structure Live (t a u h : ℕ) : Prop where
  inside : a ≼ₘ t
  free : u ≼ₘ board
  cover : t ≼ₘ (a ||| u)
  separate : a &&& u = 0
  grant : gateX t ≼ₘ h

variable {t x y a u h j : ℕ}
theorem Live.start (ht : t ≼ₘ board) : Live t 0 board allKeys :=
  ⟨zero_sub _,.refl _,ht.trans (join_right _ _),by simp,gate_sub _⟩

theorem limit_bound (a h : ℕ) : limit a h ≤ 268 := by
  change 247 + (value h/32-count (a &&& col6)) ≤ 268
  have := value_bound h
  omega

theorem Violation.exp (v : Violation t x y) (ls : Live t a u h) {s : ℕ} (hs : s ≼ₘ t) :
    spent s ≤ limit a h := by
  have hm := spent_le v.ok hs
  have hv := value_mono ((below_left (gateX t) (giveX x)).trans ls.grant)
  have hn := count_mono (ls.inside.shift 0 col6) ((below_right t col6).trans
      (col6_sub.trans ones_sub) : t &&& col6 ≼ₘ board)
  simp only [Nat.shiftRight_zero] at hn
  have hl : 32*(score t + count x + count y) + earned t y <
      7905 + (value (gateX t &&& giveX x) - 32*count (t &&& col6)) := v.low
  change spent s ≤ 247+(value h/32-count (a &&& col6))
  omega

theorem Live.apart (ls : Live t a u h) (ht : t ≼ₘ board) (hj : j∈cells u) :
    j∉cells a := by
  rw [cell_test (ls.inside.trans ht)]
  intro he
  have hh : (a &&& u).testBit (11*j)=true := by
    rw [Nat.testBit_and,he,(cell_test ls.free).mp hj];rfl
  simp [ls.separate] at hh

theorem Violation.retained (v : Violation t x y) (ls : Live t a u h)
    (hj : j∈cells u) (hu : j∈cells t) :
    (allowed (limit a h - spent a) (lack a)).testBit (11*j)=true := by
  have ha := ls.inside.trans v.ok.1
  have hf := cells_sub u hj
  have hm := v.exp ls (ls.inside.add_one ((cell_test v.ok.1).mp hu))
  rw [← atom_bit] at hm
  have he := spent_insert ha hf (ls.apart v.ok.1 hj)
  have hs := v.exp ls ls.inside
  have hb : limit a h - spent a ≤ 511 := by have := limit_bound a h;omega
  have hc : unitCost j ≤ limit a h-spent a+gain (lack a) j := by omega
  rw [bit_at,lane_allowed (lack_ok ha) hb hf,if_pos hc]
  decide

theorem Violation.filter_live (v : Violation t x y) (ls : Live t a u h) :
    Live t a (reduce a u h (lack a)) h := by
  have he : reduce a u h (lack a)=u &&& allowed (limit a h-spent a) (lack a) := rfl
  rw [he]
  refine ⟨ls.inside,(below_left u _).trans ls.free,?_,?_,ls.grant⟩
  · intro n hn
    have hu := ls.cover n hn
    rw [Nat.testBit_or,Bool.or_eq_true] at hu ⊢
    rcases hu with ha|hu
    · exact .inl ha
    have hs := (selected_bit _ n).mp ((board_eq ▸ ls.free : u ≼ₘ selectCells field) n hu)
    obtain ⟨i,_,rfl⟩ := hs
    refine .inr ?_
    rw [Nat.testBit_and,hu,v.retained ls ((cell_test ls.free).mpr hu) ((cell_test v.ok.1).mpr hn)]
    rfl
  · rw [←Nat.and_assoc,ls.separate,Nat.zero_and]

end Broadcast.Quarter
