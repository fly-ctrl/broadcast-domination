/-!
Submasks and binary subdivision for the strength-four certificates.
All masks are unbounded natural numbers. The split operation is sound
even if the proposed index has already been tested.
-/

namespace Broadcast.Packed

def Below (a b : Nat) := ∀ i, a.testBit i = true → b.testBit i = true
infix:50 " ≼ₘ " => Below

theorem sub_iff {a b : Nat} : a ≼ₘ b ↔ a &&& b = a := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases he : a.testBit i
    · rfl
    · simp [h i he]
  · intro h i hi
    have hh := congrArg (fun x : Nat => x.testBit i) h
    simpa [hi] using hh

theorem Below.refl (m : Nat) : m ≼ₘ m := fun _ h => h
theorem Below.trans {m n l : Nat} (h : m ≼ₘ n) (h' : n ≼ₘ l) : m ≼ₘ l :=
  fun i hi => h' i (h i hi)
theorem Below.eq {m n : Nat} (h : m ≼ₘ n) (h' : n ≼ₘ m) : m = n :=
  Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.mpr ⟨h i,h' i⟩
theorem below_left (a b : Nat) : a &&& b ≼ₘ a :=
  by intro i h; rw [Nat.testBit_and,Bool.and_eq_true] at h; exact h.1
theorem below_right (a b : Nat) : a &&& b ≼ₘ b :=
  by intro i h; rw [Nat.testBit_and,Bool.and_eq_true] at h; exact h.2
theorem Below.le {m n : Nat} (h : m ≼ₘ n) : m ≤ n :=
  (sub_iff.mp h) ▸ (Nat.and_le_right (n := m) (m := n))

theorem Below.shift {a b : Nat} (h : a ≼ₘ b) (s mask : Nat) :
    ((a >>> s) &&& mask) ≼ₘ ((b >>> s) &&& mask) := by
  intro i hi
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at hi ⊢
  exact ⟨h _ hi.1,hi.2⟩

theorem Below.add_one {a b i : Nat} (h : a ≼ₘ b) (hi : b.testBit i = true) :
    (a ||| 2^i) ≼ₘ b := by
  intro j hj
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
  rcases hj with hj|rfl
  · exact h j hj
  · exact hi

theorem Below.remove {a b i : Nat} (h : a ≼ₘ b) (hi : a.testBit i = false) :
    a ≼ₘ (b ^^^ 2^i) := by
  intro j hj
  have hn : i ≠ j := by rintro rfl; simp [hi] at hj
  simp [Nat.testBit_xor,h j hj,hn]

theorem below_join {m a b : Nat} (ha : a ≼ₘ m) (hb : b ≼ₘ m) :
    a ||| b ≼ₘ m := by
  intro i hi
  rw [Nat.testBit_or,Bool.or_eq_true] at hi
  exact hi.elim (ha i) (hb i)

theorem join_left (a b : Nat) : a ≼ₘ a ||| b := by
  intro i hi
  simp [hi]

theorem join_right (a b : Nat) : b ≼ₘ a ||| b := by
  intro i hi
  simp [hi]

theorem disjoint_mono {a b c : Nat} (h : a ≼ₘ b) (hd : b &&& c = 0) :
    a &&& c = 0 := by
  have he : a &&& c ≼ₘ b &&& c := by simpa using h.shift 0 c
  exact Nat.eq_zero_of_le_zero (by rw [hd] at he; exact he.le)

theorem zero_sub (x : Nat) : 0 ≼ₘ x := by rw [sub_iff]; simp

theorem single_sub {i m : Nat} : 2^i ≼ₘ m ↔ m.testBit i = true := by
  constructor
  · exact fun h => h i (by simp)
  · intro h j hj
    have := of_decide_eq_true (Nat.testBit_two_pow (n := i) (m := j) ▸ hj : decide (i = j) = true)
    rwa [← this]

def word : List Nat → Nat
  | [] => 0
  | i::is => 2^i ||| word is

theorem test_word (L : List Nat) (j : Nat) : (word L).testBit j = true ↔ j ∈ L := by
  induction L with
  | nil => simp [word]
  | cons i is ih => simp [word,ih,Nat.testBit_two_pow,eq_comm (a := i)]

theorem ext_word {m n : Nat} {L : List Nat} (hm : m ≼ₘ word L) (hn : n ≼ₘ word L)
    (h : ∀ i ∈ L, m.testBit i = n.testBit i) : m = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i ∈ L
  · exact h i hi
  have hh := mt (test_word L i).mp hi
  exact (Bool.eq_false_iff.mpr (mt (hm i) hh)).trans (Bool.eq_false_iff.mpr (mt (hn i) hh)).symm

def proper : List Nat → Bool
  | [] => true
  | i::is => word is < 2^i && proper is

theorem expand {L : List Nat} (hl : proper L = true) (m : Nat) :
    m &&& word L = (L.map (fun i => if m.testBit i then 2^i else 0)).sum := by
  induction L with
  | nil => simp [word]
  | cons i is ih =>
    simp only [proper,Bool.and_eq_true,decide_eq_true_eq] at hl
    rw [word,Nat.and_or_distrib_left,List.map_cons,List.sum_cons,← ih hl.2]
    by_cases he : m.testBit i = true
    · rw [if_pos he,Nat.and_comm m,sub_iff.mp (single_sub.mpr he),Nat.or_comm,
        Nat.or_two_pow_eq_add_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right hl.1),Nat.add_comm]
    · have h0 : m &&& 2^i = 0 := by
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases hi : i = j
        · subst j; simp [he]
        · simp [hi]
      rw [if_neg he,h0,Nat.zero_or,Nat.zero_add]

end Broadcast.Packed
