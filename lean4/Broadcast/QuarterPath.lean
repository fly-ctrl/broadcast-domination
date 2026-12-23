import Broadcast.QuarterCalc
/-! Paths to kernel-sized subtrees of the quarter check. At every
split the current settlement must also succeed. -/
namespace Broadcast.Quarter

inductive Work where
  | seek (n a u h : Nat)
  | rest (n k a u h pool : Nat)

def Work.run : Work → Bool
  | .seek n a u h => dfs n a u h
  | .rest n k a u h pool => subcases (dfs n) a k u h pool

def children (n k a u h pool : Nat) : Work × Work :=
  let b := lowest pool
  let v := Nat.xor u b
  (.seek n (Nat.lor a b) v (retain h b true),
   .rest n k a v (retain h b false) (Nat.xor pool b))

def Work.expand : Work → Bool × Work × Work
  | .seek (n+1) a u h =>
    let r := deficit (signal a)
    let avail := reduce a u h r
    let d := openBits r
    (!(Nat.beq d 0) || complete a r, children n 80 a avail h (choices avail d))
  | .rest n (k+1) a u h pool => (true,children n k a u h pool)
  | w => (false,w,w)

theorem children_ok (n k a u h pool : Nat)
    (hl : (children n k a u h pool).1.run=true) (hr : (children n k a u h pool).2.run=true) :
    subcases (dfs n) a (k+1) u h pool=true := by
  rw [subcases]
  cases Nat.beq pool 0
  · exact Bool.and_eq_true_iff.mpr ⟨hl,hr⟩
  · rfl

theorem Work.sound (w : Work) (ht : w.expand.1=true)
    (hl : w.expand.2.1.run=true) (hr : w.expand.2.2.run=true) : w.run=true := by
  cases w with
  | seek n a u h =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [Work.run,dfs]
      let r := deficit (signal a)
      cases prune a (deficit (signal a)) h
      · cases noWay (deficit (signal a)) (reduce a u h (deficit (signal a)))
        · simp only [Bool.cond_false,Bool.and_eq_true]
          exact ⟨ht, children_ok n 80 a (reduce a u h r) h
            (choices (reduce a u h r) (openBits r)) hl hr⟩
        · rfl
      · rfl
  | rest n k a u h pool =>
    cases k with
    | zero => contradiction
    | succ k => exact children_ok n k a u h pool hl hr

def trail : Nat → Nat → Work
  | 0,_ => .seek 82 0 board allKeys
  | d+1,m =>
    let w := trail d (m/2)
    bif Nat.beq (m%2) 0 then w.expand.2.1 else w.expand.2.2

def Claim (d m : Nat) := (trail d m).run=true

theorem merge (d m : Nat)
    (hc : (trail d m).expand.1=true)
    (hl : Claim (d+1) (2*m)) (hr : Claim (d+1) (2*m+1)) : Claim d m := by
  unfold Claim
  apply Work.sound (trail d m) hc
  · simpa only [Claim,trail,Bool.cond_false,Bool.cond_true,show 2*m/2=m by omega,
      show Nat.beq (2*m%2) 0 = true by rw [show 2*m%2=0 by omega];rfl] using hl
  · simpa only [Claim,trail,Bool.cond_false,Bool.cond_true,show (2*m+1)/2=m by omega,
      show Nat.beq ((2*m+1)%2) 0 = false by rw [show (2*m+1)%2=1 by omega];rfl] using hr

theorem finish (d m : Nat) (h : (trail d m).run=true) : Claim d m := h

end Broadcast.Quarter
