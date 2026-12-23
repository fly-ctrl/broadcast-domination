import Broadcast.Branches

/-! A second, independent, exhaustive check at one receiver.
This part does not know about the sender-side branch bounds. -/

namespace Broadcast.Branch

def Fee.raw (X : Bits) (b : Fee) := b.row.cost.eval X b.args

def Fee.charge (X : Bits) (b : Fee) := bif X b.dest then b.raw X - 1 else 0

def Fee.accept (X : Bits) (b : Fee) := !X b.dest || b.raw X != 0

def Fee.small (b : Fee) : Bool := b.dest < 13 && b.args.all (· < 13)

def charge (L : List Fee) (X : Bits) := (L.map (Fee.charge X)).sum

def contribution (X : Bits) (i w : Nat) : Nat := bif X i then w else 0

def sig3 (X : Bits) :=
  contribution X 0 3 + contribution X 1 2 + contribution X 2 2 +
  contribution X 3 2 + contribution X 4 2 + contribution X 5 1 +
  contribution X 6 1 + contribution X 7 1 + contribution X 8 1 +
  contribution X 9 1 + contribution X 10 1 + contribution X 11 1 +
  contribution X 12 1

def receiver (L : List Fee) (r K m : Nat) : Bool :=
  let X := m.testBit
  sig3 X < r || (L.all (Fee.accept X) && K ≤ charge L X)

def interval (test : Nat → Bool) : Nat → Nat → Bool
  | 0,m => test m
  | d+1,m => interval test d (2*m) && interval test d (2*m+1)

theorem interval_ok {test : Nat → Bool} {d m : Nat} (h : interval test d m = true)
    (i : Nat) (hi : i < 2^d) : test (m*2^d+i) = true := by
  induction d generalizing i m with
  | zero =>
    have hh : i = 0 := by simp at hi; omega
    simpa [hh,interval] using h
  | succ d ih =>
    rw [interval,Bool.and_eq_true] at h
    rw [Nat.pow_succ] at hi ⊢
    by_cases he : i < 2^d
    · rw [show m*(2^d*2)+i = (2*m)*2^d+i by
        rw [← Nat.mul_assoc, Nat.mul_comm (m*2^d), ← Nat.mul_assoc]]
      exact ih h.1 i he
    · have h' := ih h.2 (i-2^d) (by omega)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm 2] at h'
      rwa [show m*(2^d*2)+i = m*(2^d*2)+2^d+(i-2^d) by omega, ← Nat.mul_assoc]

theorem interval_glue {test : Nat → Bool} (d m : Nat)
    (a : interval test d (2*m) = true) (b : interval test d (2*m+1) = true) :
    interval test (d+1) m = true := by rw [interval,a,b]; rfl

def mask : Nat → Bits → Nat
  | 0,_ => 0
  | d+1,X => 2 * mask d (fun i => X (i+1)) + (X 0).toNat

theorem mask_lt (d : Nat) (X : Bits) : mask d X < 2^d := by
  induction d generalizing X with
  | zero => simp [mask]
  | succ d ih =>
    rw [mask,Nat.pow_succ]
    have := ih (fun i => X (i+1))
    cases X 0 <;> simp [Bool.toNat] <;> omega

theorem mask_bit {d i : Nat} (X : Bits) (h : i < d) : (mask d X).testBit i = X i := by
  induction d generalizing X i with
  | zero => omega
  | succ d ih =>
    rw [mask]
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      cases X 0 <;> simp [Bool.toNat,Nat.add_mod]
    | succ i =>
      rw [Nat.testBit_succ]
      have he (n : Nat) (b : Bool) : (2*n + b.toNat) / 2 = n := by
        cases b <;> simp [Bool.toNat] <;> omega
      rw [he]
      exact ih _ (by omega)

theorem sig_mask (X : Bits) : sig3 ((mask 13 X).testBit) = sig3 X := by
  have e : ∀ i w, i < 13 → contribution ((mask 13 X).testBit) i w = contribution X i w := by
    intro i w hi
    simp only [contribution,mask_bit X hi]
  simp (disch := decide) only [sig3,e]

theorem Tree.eval_congr (d : Tree) (X Y : Bits) (ks : List Nat)
    (h : ∀ k ∈ ks, X k = Y k) : d.eval X ks = d.eval Y ks := by
  induction d generalizing ks with
  | leaf => rfl
  | fork n l r il ir =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      have h' : ∀ i ∈ ks, X i = Y i := fun i hi => h i (List.mem_cons_of_mem _ hi)
      rw [Tree.eval,Tree.eval,h k (by simp),il ks h',ir ks h']

theorem fee_mask {b : Fee} (h : b.small = true) (X : Bits) :
    b.charge ((mask 13 X).testBit) = b.charge X ∧ b.accept ((mask 13 X).testBit) = b.accept X := by
  simp [Fee.small] at h
  have he : b.raw ((mask 13 X).testBit) = b.raw X :=
    Tree.eval_congr _ _ _ _ (fun k hk => mask_bit X (h.2 _ hk))
  simp [Fee.charge,Fee.accept,he,mask_bit X h.1]

def Adequate (L : List Fee) (r K : Nat) : Prop :=
  ∀ X, r ≤ sig3 X → K ≤ charge L X ∧ ∀ b ∈ L, X b.dest = true → b.raw X ≠ 0

theorem receiver_ok {L : List Fee} {r K : Nat} (hs : L.all Fee.small = true)
    (hc : interval (receiver L r K) 13 0 = true) : Adequate L r K := by
  intro X h
  have hp := interval_ok hc (mask 13 X) (mask_lt 13 X)
  rw [Nat.zero_mul,Nat.zero_add,receiver] at hp
  simp only [sig_mask,Bool.or_eq_true,decide_eq_true_eq, Bool.and_eq_true,List.all_eq_true] at hp
  have hp' := hp.resolve_left (Nat.not_lt_of_ge h)
  have eq := fun b hb => fee_mask (List.all_eq_true.mp hs b hb) X
  constructor
  · have he : charge L ((mask 13 X).testBit) = charge L X := by
      unfold charge
      exact congrArg List.sum (List.map_congr_left fun b hb => (eq b hb).1)
    exact he ▸ hp'.2
  · intro b hb hX
    have hb' := (eq b hb).2 ▸ hp'.1 b hb
    simpa [Fee.accept,hX] using hb'

end Broadcast.Branch
