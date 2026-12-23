import Broadcast.Motions
/-! Only lexicographically maximal masks need be priced. The rank is
a natural number that decreases whenever a relabeling wins. -/
namespace Broadcast.Packed

def penalty (m : Nat) : List Nat → Nat
  | [] => 0
  | i::is => (bif m.testBit i then 0 else 2^is.length) + penalty m is

theorem penalty_lt (m : Nat) (L : List Nat) : penalty m L < 2^L.length := by
  induction L with
  | nil => simp [penalty]
  | cons i L ih =>
    rw [List.length_cons,Nat.pow_succ,penalty]
    cases m.testBit i <;> simp only [cond_true,cond_false] <;> omega

def loses (l u : Nat) : Wiring → Bool
  | [] => false
  | (i,j)::t =>
    bif i == j then loses l u t else
    bif l.testBit i then l.testBit j && loses l u t else
    bif u.testBit i then false else
    bif l.testBit j then true else
    !(u.testBit j) && loses l u t

theorem loses_rank {m l u : Nat} (hl : l ≼ₘ m) (hu : m ≼ₘ u) {w : Wiring}
    (he : loses l u w = true) :
    penalty m (w.map Prod.snd) < penalty m (w.map Prod.fst) := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    obtain ⟨i,j⟩ := a
    simp only [List.map_cons,penalty,List.length_map]
    rw [loses] at he
    by_cases hr : i = j
    · subst j
      simp only [beq_self_eq_true,cond_true] at he
      exact Nat.add_lt_add_left (ih he) _
    simp only [beq_eq_false_iff_ne.mpr hr,cond_false] at he
    cases h₁ : l.testBit i
    · rw [h₁,cond_false] at he
      cases h₂ : u.testBit i
      · rw [h₂,cond_false] at he
        have h₃ := Bool.eq_false_iff.mpr (mt (hu i) (by simp [h₂]))
        rw [h₃,cond_false]
        cases hj : l.testBit j
        · rw [hj,cond_false,Bool.and_eq_true,Bool.not_eq_true'] at he
          have hj' := Bool.eq_false_iff.mpr (mt (hu j) (by simp [he.1]))
          rw [hj',cond_false]
          exact Nat.add_lt_add_left (ih he.2) _
        · rw [hl j hj,cond_true]
          have ht := penalty_lt m (w.map Prod.snd)
          rw [List.length_map] at ht
          omega
      · simp [h₂] at he
    · rw [h₁,cond_true,Bool.and_eq_true] at he
      rw [hl i h₁,hl j he.1]
      exact Nat.add_lt_add_left (ih he.2) _

def Canon (m : Nat) :=
  ∀ f ∈ motions, penalty m order6 ≤ penalty m (f.wires.map Prod.snd)

def skip (l u k : Nat) : Bool :=
  match motions[k]? with
  | none => false
  | some f => loses l u f.wires

theorem fixed_order : motions.all (fun f => f.wires.map Prod.fst == order6) = true := by
  decide +kernel

theorem skipped {m l u k : Nat} (hl : l ≼ₘ m) (hu : m ≼ₘ u)
    (hc : Canon m) (h : skip l u k = true) : False := by
  unfold skip at h
  cases he : motions[k]? with
  | none => simp [he] at h
  | some f =>
    rw [he] at h
    have hm := List.mem_of_getElem? he
    have ht := loses_rank hl hu (w := f.wires) h
    have hw := List.all_eq_true.mp fixed_order f hm
    rw [beq_iff_eq] at hw
    rw [hw] at ht
    exact Nat.not_lt_of_ge (hc f hm) ht

end Broadcast.Packed
