import Broadcast.Threshold
import Mathlib.Data.Nat.Log
/-! Instrument the doubling and bisection of §16 by recording the
arguments of predicate calls. Count tests without assigning a machine
cost to an integer operation. No monotonicity is needed for the cost. -/
namespace Broadcast.Threshold
variable {f : ℕ → Bool} {a b k l h : ℕ}

def expand (f : ℕ → Bool) (b a : ℕ) : ℕ × List ℕ :=
  if f a then (a,[a]) else
    if 0<a ∧ a<b then
      let (z,t) := expand f b (2*a)
      (z,a::t)
    else (a,[a])
termination_by b-a
decreasing_by omega

def bisect (f : ℕ → Bool) (l h : ℕ) : ℕ × List ℕ :=
  if l<h then
    let m := (l+h)/2
    let (z,t) := if f m then bisect f l m else bisect f (m+1) h
    (z,m::t)
  else (l,[])
termination_by h-l
decreasing_by all_goals omega

def traced (f : ℕ → Bool) (b : ℕ) : ℕ × List ℕ :=
  let e := expand f b 1
  let v := bisect f 0 e.1
  (v.1,e.2 ++ v.2)

theorem expand_bounded (f : ℕ → Bool) (ha : 0<a) (hc : b≤a*2^k) :
    (expand f b a).1 = doubleTo f b a ∧ (expand f b a).1 ≤ a*2^k ∧
      (expand f b a).2.length ≤ k+1 := by
  induction k generalizing a with
  | zero =>
    simp only [pow_zero,mul_one] at hc
    rw [expand,doubleTo]
    simp [not_lt.mpr hc]
  | succ k ih =>
    have he : a*2^(k+1) = (2*a)*2^k := by ring
    have hh := ih (a:=2*a) (by omega) (by rw [←he];exact hc)
    have hp : a≤a*2^(k+1) := Nat.le_mul_of_pos_right _ (by positivity)
    rw [expand,doubleTo]
    split
    · exact ⟨rfl,hp,by simp⟩
    split
    · rw [he]
      exact ⟨hh.1,hh.2.1,Nat.succ_le_succ hh.2.2⟩
    exact ⟨rfl,hp,by simp⟩

theorem bisect_bounded (f : ℕ → Bool) (hc : h-l<2^k) :
    (bisect f l h).1 = binary f l h ∧ (bisect f l h).2.length ≤ k := by
  induction k generalizing l h with
  | zero =>
    rw [pow_zero] at hc
    rw [bisect,binary,if_neg (by omega),if_neg (by omega)]
    exact ⟨rfl,le_rfl⟩
  | succ k ih =>
    rw [pow_succ] at hc
    rw [bisect,binary]
    by_cases hl : l<h
    · rw [if_pos hl,if_pos hl]
      dsimp only
      split
      · have hh := ih (l:=l) (h:=(l+h)/2) (by omega)
        exact ⟨hh.1,Nat.succ_le_succ hh.2⟩
      · have hh := ih (l:=(l+h)/2+1) (h:=h) (by omega)
        exact ⟨hh.1,Nat.succ_le_succ hh.2⟩
    rw [if_neg hl,if_neg hl]
    exact ⟨rfl,Nat.zero_le _⟩

theorem traced_bound (f : ℕ → Bool) (b : ℕ) :
    (traced f b).1 = minimize f b ∧ (traced f b).2.length ≤ 2*Nat.clog 2 b+2 := by
  let k := Nat.clog 2 b
  have hx := expand_bounded (a:=1) (k:=k) (b:=b) f (by decide)
    (by rw [one_mul];exact Nat.le_pow_clog (by decide) _)
  have hy := bisect_bounded (l:=0) (h:=(expand f b 1).1) (k:=k+1) f (by
    have h := hx.2.1
    have hp : 0<2^k := by positivity
    rw [pow_succ];omega)
  refine ⟨hy.1.trans (congrArg (binary f 0) hx.1),?_⟩
  dsimp only [traced]
  rw [List.length_append]
  exact (Nat.add_le_add hx.2.2 hy.2).trans (by unfold k;omega)

end Broadcast.Threshold
