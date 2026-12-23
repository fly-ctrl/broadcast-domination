import Broadcast.Base
/-! Total doubling and binary search. Only the specification needs
an a priori upper bound. The tested predicate can be any monotone
Boolean function of a natural number. -/
namespace Broadcast.Threshold
set_option autoImplicit false

def binary (test : ℕ → Bool) (lo hi : ℕ) : ℕ :=
  if lo < hi then
    let mid := (lo+hi)/2
    if test mid then binary test lo mid else binary test (mid+1) hi
  else lo
termination_by hi-lo
decreasing_by all_goals omega

def doubleTo (test : ℕ → Bool) (bound a : ℕ) : ℕ :=
  if test a then a else
    if 0<a ∧ a<bound then doubleTo test bound (2*a) else a
termination_by bound-a
decreasing_by omega

def minimize (test : ℕ → Bool) (bound : ℕ) := binary test 0 (doubleTo test bound 1)

variable {f : ℕ → Bool} {a lo hi bound : ℕ}
def Increasing (f : ℕ → Bool) := ∀ {i j}, i≤j → f i=true → f j=true

theorem binary_spec (m : Increasing f) (hl : lo≤hi) (hh : f hi=true) :
    ∀ t, binary f lo hi ≤ t ↔ lo≤t ∧ f t=true := by
  generalize he : hi-lo = k
  induction k using Nat.strong_induction_on generalizing lo hi with
  | h k ih =>
    rw [binary]
    split
    next h =>
      dsimp
      split
      next hx =>
        exact ih ((lo+hi)/2 - lo) (by omega)
          (lo:=lo) (hi:=(lo+hi)/2) (by omega) hx rfl
      next hx =>
        intro t
        have hu := ih (hi-((lo+hi)/2+1)) (by omega)
          (lo:=(lo+hi)/2+1) (hi:=hi) (by omega) hh rfl t
        rw [hu]
        exact ⟨fun h' => ⟨by omega,h'.2⟩,fun h' =>
          ⟨Nat.succ_le_of_lt (lt_of_not_ge fun hle => hx (m hle h'.2)),h'.2⟩⟩
    next h =>
      exact fun _ => ⟨fun hh' => ⟨hh',m (by omega) hh⟩,And.left⟩

theorem double_spec (m : Increasing f) (hb : f bound=true) (ha : 0<a) :
    f (doubleTo f bound a)=true := by
  generalize he : bound-a = k
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    rw [doubleTo]
    split
    · assumption
    split
    · exact ih (bound-2*a) (by omega) (a:=2*a) (by omega) rfl
    · exact m (by omega) hb

theorem least (m : Increasing f) (hb : f bound=true) :
    ∀ t, minimize f bound ≤ t ↔ f t=true := by
  intro t
  rw [minimize,binary_spec m (Nat.zero_le _) (double_spec m hb (by decide)) t]
  simp

end Broadcast.Threshold
