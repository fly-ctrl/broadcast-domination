import Broadcast.Branches
import Broadcast.PriceData
/-! A strengthened form of the 40-bit check. Both a numerical
bound and an implication for equality follow from the same traversal.
The stated positions are linked to actual coordinates separately. -/
namespace Broadcast.Branch
open Broadcast.Packed (Dict)

def marks : List Nat := [504,498,426,582,510,492,420,576,348,660,432,588,516,486,414,570,342,654,270,738,354,666,438,594,522,480,408,564,336,648,264,732,192,816,276,744,360,672,444,600,528]
def mark (i : Nat) := marks[i]?.getD 0
def put (i m : Nat) (x : Bool) := bif x then m ||| (1 <<< mark i) else m
def prefixMask (X : Bits) : Nat → Nat
  | 0 => 0
  | i+1 => put i (prefixMask X i) (X i)

def fixed (X : Bits) : Bits := fun i => if i=0 then true else X i

def stamp (K : Dict) (W : Nat) (s : State) (X : Bits) : Prop :=
  s.Goal W X ∧ (s.Goal (W-1) X ∨ K.atKey (prefixMask (fixed X) 41) 0=1)

theorem stamp_step {K : Dict} {W i : Nat} {X : Bits} {s : State} :
    stamp K W (s.step i (X i)) X ↔ stamp K W s X := by
  rw [stamp,stamp,State.step_goal,State.step_goal]

def walk (K : Dict) (W : Nat) : Nat → Nat → Nat → State → Bool
  | 0,_,m,s => s.done (W-1) || (s.done W && K.atKey m 0 == 1)
  | k+1,i,m,s => s.done (W-1) ||
      (walk K W k (i+1) m (s.step i false) &&
       walk K W k (i+1) (put i m true) (s.step i true))

theorem early {K : Dict} {W : Nat} {s : State} (h : s.Well) (he : s.done (W-1)=true)
    (X : Bits) : stamp K W s X := by
  have hg := State.done_goal h he X
  exact ⟨fun hz => Nat.le_trans (hg hz) (Nat.add_le_add_right (Nat.sub_le W 1) _),Or.inl hg⟩

theorem walk_ok {K : Dict} {W k i m : Nat} {s : State} (h : s.Well)
    (hi : 1 ≤ i) (hn : i+k=41) (hw : walk K W k i m s = true) (X : Bits) (he : prefixMask (fixed X) i=m) :
    stamp K W s X := by
  induction k generalizing i m s with
  | zero =>
    have : i=41 := hn
    subst i
    rw [walk,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hw
    rcases hw with h'|⟨hv,hk⟩
    · exact early h h' X
    · exact ⟨State.done_goal h hv X,Or.inr (by rw [he,hk])⟩
  | succ k ih =>
    rw [walk,Bool.or_eq_true,Bool.and_eq_true] at hw
    rcases hw with h'|⟨hv,hk⟩
    · exact early h h' X
    apply (stamp_step (i:=i)).mp
    cases ht : X i
    · exact ih (State.step_well h _ _) (by omega) (by omega) hv (by rw [prefixMask,he,show fixed X i=X i from if_neg (by omega),ht]; rfl)
    · exact ih (State.step_well h _ _) (by omega) (by omega) hk (by rw [prefixMask,he,show fixed X i=X i from if_neg (by omega),ht])

def trail : Nat → Nat → Nat
  | 0,_ => put 0 0 true
  | d+1,m => put (d+1) (trail d (m/2)) (m%2 == 1)

def Stamped (K : Dict) (W : Nat) (s : State) (d m : Nat) : Prop :=
  (path s d m).Well → ∀ X, prefixMask (fixed X) (d+1)=trail d m → stamp K W (path s d m) X

theorem verify_stamp {K : Dict} {W d m : Nat} {s : State} (hd : d ≤ 40)
    (h : walk K W (40-d) (d+1) (trail d m) (path s d m) = true) : Stamped K W s d m :=
  fun hw X hx => walk_ok hw (by omega) (by omega) h X hx

theorem join {K : Dict} {W : Nat} {s : State} (d m : Nat)
    (h0 : Stamped K W s (d+1) (2*m)) (h1 : Stamped K W s (d+1) (2*m+1)) :
    Stamped K W s d m := by
  unfold Stamped at h0 h1
  rw [path,trail,show 2*m / 2 = m by omega,show 2*m % 2 = 0 by omega] at h0
  rw [path,trail,show (2*m+1) / 2 = m by omega,show (2*m+1) % 2 = 1 by omega] at h1
  intro h X he
  apply (stamp_step (i:=d+1)).mp
  cases hv : X (d+1)
  · exact h0 (State.step_well h _ _) X (by rw [prefixMask,he,show fixed X (d+1)=X (d+1) from if_neg (by omega),hv]; rfl)
  · exact h1 (State.step_well h _ _) X (by rw [prefixMask,he,show fixed X (d+1)=X (d+1) from if_neg (by omega),hv]; rfl)

theorem Stamped.root {K : Dict} {W : Nat} {s : State} (h : Stamped K W s 0 0) (hw : s.Well)
    (X : Bits) : stamp K W s X := h hw X rfl

theorem Stamped.full {K : Dict} {W : Nat} {s : State} (h : Stamped K W s 0 0) :
    Full W s 0 0 := fun hw X => (h.root hw X).1

end Broadcast.Branch
