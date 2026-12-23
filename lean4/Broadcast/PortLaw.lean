import Broadcast.Expense
/-! The table merely defines a function. We require order for upper
bounds under erasure and check the needed partial tests against the
full masks. No optimality property of the table is assumed. -/
namespace Broadcast.Quarter
open Packed Finset

theorem Scale.bound {s : Scale} {lo hi : ℕ} (h : s.bounded lo hi=true) (m : ℕ) :
    lo ≤ s.read m ∧ s.read m ≤ hi := by
  induction s with
  | tier n => simpa only [bounded,Bool.and_eq_true,Nat.ble_eq,read] using h
  | cut x l r il ir =>
    rw [bounded,Bool.and_eq_true] at h
    rw [read]
    cases Nat.ble m x
    · exact ir h.2
    · exact il h.1

theorem Scale.laws {s : Scale} (h : s.sorted=true) :
    (∀ m, s.read m ≤ s.top) ∧ Monotone (fun m => s.read m) := by
  induction s with
  | tier n => exact ⟨fun _ => le_rfl,fun _ _ _ => le_rfl⟩
  | cut x l r il ir =>
    rw [sorted,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨hl,hl'⟩ := il h.1.1
    obtain ⟨hr,hr'⟩ := ir h.1.2
    have hm (i j : ℕ) : l.read i ≤ r.read j := (hl i).trans (bound h.2 j).1
    constructor
    · intro m
      rw [top,read]
      cases Nat.ble m x
      · exact hr _
      · exact (hm m m).trans (hr _)
    · intro i j hij
      simp only [read]
      cases hi : Nat.ble i x <;> cases hj : Nat.ble j x
      · exact hr' hij
      · rw [Nat.ble_eq] at hj
        have : i ≤ x := hij.trans hj
        rw [← Nat.ble_eq, hi] at this
        contradiction
      · exact hm _ _
      · exact hl' hij

theorem tiers_ok : tiers.sorted=true ∧ tiers.top ≤ 703 ∧ value 0=0 := by decide +kernel
theorem value_mono {x y : ℕ} (h : x ≼ₘ y) : value x ≤ value y :=
  (Scale.laws tiers_ok.1).2 h.le
theorem value_bound (x : ℕ) : value x ≤ 703 :=
  ((Scale.laws tiers_ok.1).1 x).trans tiers_ok.2.1

theorem gate_row (a : ℕ) : gateX a = screen allKeys (gazeX a) checks := by rfl
theorem gate_col (a b : ℕ) : gateY a b = screen allKeys (gazeY a b) checks := by rfl
theorem give_row (a : ℕ) : giveX a = screen allKeys (gazeX a) offers := by rfl
theorem give_col (a : ℕ) : giveY a = screen allKeys (gazeY a 0) offers := by rfl

theorem screen_upper (a : ℕ) (f : Tap → Bool) (L : List Tap) :
    screen a f L ≼ₘ a := by
  induction L with
  | nil => exact .refl _
  | cons t l ih => exact (below_right (t.see (f t)) _).trans ih

theorem screen_test {a : ℕ} {f : Tap → Bool} {L : List Tap} {t : Tap} (ht : t∈L) :
    screen a f L ≼ₘ t.see (f t) := by
  induction L with
  | nil => contradiction
  | cons u L ih =>
    rw [screen]
    rcases List.mem_cons.mp ht with rfl|h
    · exact below_left _ _
    · exact (below_right _ _).trans (ih h)

theorem meet_sub {a b c : ℕ} (ha : c ≼ₘ a) (hb : c ≼ₘ b) : c ≼ₘ a &&& b := by
  intro i hi
  rw [Nat.testBit_and,Bool.and_eq_true]
  exact ⟨ha i hi,hb i hi⟩

theorem screen_lower {a c : ℕ} {f : Tap → Bool} {L : List Tap}
    (ha : c ≼ₘ a) (h : ∀ t ∈ L, c ≼ₘ t.see (f t)) : c ≼ₘ screen a f L := by
  induction L with
  | nil => exact ha
  | cons u L ih =>
    exact meet_sub (h _ (by simp)) (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

theorem gate_sub (a : ℕ) : gateX a ≼ₘ allKeys := by rw [gate_row];apply screen_upper

def tapOK (j : ℕ) :=
  !has (atom j) focus || checks.any (fun t =>
    t.next==atom j && t.no==offAt (atom j) && t.yes==onAt (atom j))

theorem tap_table : ∀ j∈field, tapOK j=true := by decide +kernel

theorem has_atom (a j : ℕ) : has a (atom j) = a.testBit (11*j) := by
  rw [atom_bit,has]
  have h : a &&& 2^(11*j) = if a.testBit (11*j) then 2^(11*j) else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : 11*j=i
    · subst i;cases h : a.testBit (11*j) <;> simp [h]
    · rw [Nat.testBit_and,Nat.testBit_two_pow]
      split <;> simp [hi]
  change (!(Nat.beq (a &&& 2^(11*j)) 0)) = _
  rw [h]
  cases a.testBit (11*j)
  · rfl
  · simp only [if_true,Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro hv
    rw [Nat.beq_eq] at hv
    exact pow_ne_zero _ (by decide) hv

theorem retain_ok {a h j : ℕ} (hj : j∈field) (hc : gateX a ≼ₘ h) :
    gateX a ≼ₘ retain h (atom j) (a.testBit (11*j)) := by
  unfold retain
  cases he : Nat.beq (Nat.land (atom j) focus) 0
  · have h' := tap_table j hj
    rw [tapOK,has,he] at h'
    simp only [Bool.not_false,Bool.not_true,Bool.false_or,List.any_eq_true,
      Bool.and_eq_true,beq_iff_eq] at h'
    obtain ⟨t,ht,⟨he₁,he₂⟩,he₃⟩ := h'
    have hu : gateX a ≼ₘ t.see (gazeX a t) := by rw [gate_row];exact screen_test ht
    simp only [Tap.see,gazeX,he₁,he₂,he₃,has_atom] at hu
    exact meet_sub hc hu
  · exact hc

end Broadcast.Quarter
