import Broadcast.QuarterPath
/-! A sharper leaf test. If X contains the required bits, its cardinality
is at least their count j. At size i the right-hand side may therefore
use max j i. For the actual size this is exactly i. At impossible sizes
it avoids requiring a payment from an empty class of offers.
Every successful coarse test is promoted by proof, including all
previously checked branches. -/
namespace Broadcast.Quarter
set_option autoImplicit false

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " %ₙ " => Nat.mod
local infixl:75 " ⊳ " => Nat.shiftRight
local infixl:60 " ∩ₙ " => Nat.land
local infixl:55 " ∪ₙ " => Nat.lor
local infixl:58 " ⊕ₙ " => Nat.xor
local infix:50 " =ₙ " => Nat.beq

def byCount (m lim j : Nat) : Nat → Bool
  | 0 => Nat.ble (7905 +ₙ value (m ∩ₙ sizeAt 0)) (lim +ₙ 32 *ₙ j)
  | n+1 => Nat.ble (7905 +ₙ value (m ∩ₙ sizeAt (n+1))) (lim +ₙ 32 *ₙ (max j (n+1))) && byCount m lim j n

def settleAt (a c x y : Nat) (avoid : Bool) : Bool :=
  let m := matched a x avoid
  let d := 32 *ₙ (c +ₙ count y)
  let base := d +ₙ 32 *ₙ count x
  let top := value m
  let paid := 32 *ₙ count (a ∩ₙ col6)
  let goal := 7905
  bif Nat.ble goal base && Nat.ble (goal +ₙ top) (base +ₙ paid) then true else
  let credit := earned a y
  let extra := credit +ₙ paid
  Nat.ble goal (base +ₙ credit) &&
    (Nat.ble (goal +ₙ top) (base +ₙ extra) ||
      byCount m (d +ₙ extra) (count x) 8)

def completeAt (a r : Nat) : Bool :=
  let c := score a
  let nonzero := (3 *ₙ ones +ₙ r) ⊳ 2
  let x := nonzero ∩ₙ col7
  let y := nonzero ∩ₙ row7
  bif (r ∩ₙ (3 *ₙ center)) =ₙ center then
    settleAt a c x (y -ₙ center) false && settleAt a c (x -ₙ center) y true
  else settleAt a c x y false

def dfsAt : Nat → Job
  | 0,_,_,_ => false
  | n+1,a,u,h =>
    let r := deficit (signal a)
    bif prune a r h then true else
    let avail := reduce a u h r
    bif noWay r avail then true else
    let demand := openBits r
    (!(demand =ₙ 0) || completeAt a r) &&
      subcases (dfsAt n) a 81 avail h (choices avail demand)

def Work.accepts : Work → Bool
  | .seek n a u h => dfsAt n a u h
  | .rest n k a u h pool => subcases (dfsAt n) a k u h pool

def Work.checkSplit : Work → Bool × Work × Work
  | .seek (n+1) a u h =>
    let r := deficit (signal a)
    let avail := reduce a u h r
    let d := openBits r
    (!(Nat.beq d 0) || completeAt a r, children n 80 a avail h (choices avail d))
  | .rest n (k+1) a u h pool => (true,children n k a u h pool)
  | w => (false,w,w)

theorem children_at (n k a u h pool : Nat)
    (hl : (children n k a u h pool).1.accepts=true) (hr : (children n k a u h pool).2.accepts=true) :
    subcases (dfsAt n) a (k+1) u h pool=true := by
  rw [subcases]
  cases Nat.beq pool 0
  · exact Bool.and_eq_true_iff.mpr ⟨hl,hr⟩
  · rfl

theorem Work.split_at (w : Work) (ht : w.checkSplit.1=true)
    (hl : w.checkSplit.2.1.accepts=true) (hr : w.checkSplit.2.2.accepts=true) : w.accepts=true := by
  cases w with
  | seek n a u h =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [Work.accepts,dfsAt]
      let r := deficit (signal a)
      cases prune a (deficit (signal a)) h
      · cases noWay (deficit (signal a)) (reduce a u h (deficit (signal a)))
        · simp only [Bool.cond_false,Bool.and_eq_true]
          exact ⟨ht, children_at n 80 a (reduce a u h r) h
            (choices (reduce a u h r) (openBits r)) hl hr⟩
        · rfl
      · rfl
  | rest n k a u h pool =>
    cases k with
    | zero => contradiction
    | succ k => exact children_at n k a u h pool hl hr

theorem Work.split_eq (w : Work) : w.checkSplit.2 = w.expand.2 := by
  cases w with
  | seek n _ _ _ => cases n <;> rfl
  | rest _ k _ _ _ _ => cases k <;> rfl

def Counted (d m : Nat) := (trail d m).accepts=true

theorem joinAt (d m : Nat)
    (hc : (trail d m).checkSplit.1=true)
    (hl : Counted (d+1) (2*m)) (hr : Counted (d+1) (2*m+1)) : Counted d m := by
  unfold Counted
  apply Work.split_at (trail d m) hc <;> rw [Work.split_eq]
  · simpa only [Counted,trail,Bool.cond_false,Bool.cond_true,show 2*m/2=m by omega,
      show Nat.beq (2*m%2) 0 = true by rw [show 2*m%2=0 by omega];rfl] using hl
  · simpa only [Counted,trail,Bool.cond_false,Bool.cond_true,show (2*m+1)/2=m by omega,
      show Nat.beq ((2*m+1)%2) 0 = false by rw [show (2*m+1)%2=1 by omega];rfl] using hr

theorem closeAt (d m : Nat) (h : (trail d m).accepts=true) : Counted d m := h


theorem count_weaker {m lim k : Nat} (j : Nat) (h : bySize m lim k=true) :
    byCount m lim j k=true := by
  induction k with
  | zero =>
    rw [bySize,Nat.ble_eq] at h
    rw [byCount,Nat.ble_eq]
    exact Nat.le_trans h (Nat.le_add_right ..)
  | succ n ih =>
    rw [bySize,Bool.and_eq_true,Nat.ble_eq] at h
    rw [byCount,Bool.and_eq_true,Nat.ble_eq]
    exact ⟨Nat.le_trans h.1 (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_max_right ..)) _),ih h.2⟩

theorem branch_weaker {f g h j : Bool} (b : Bool)
    (hf : f=true → h=true) (hg : g=true → j=true) (hs : (bif b then f else g)=true) :
    (bif b then h else j)=true := by
  cases b
  · exact hg hs
  · exact hf hs

theorem both_weaker {f g h j : Bool} (hf : f=true → h=true) (hg : g=true → j=true)
    (hs : (f && g)=true) : (h && j)=true := by
  rw [Bool.and_eq_true] at hs ⊢
  exact ⟨hf hs.1,hg hs.2⟩

theorem either_weaker {g j : Bool} (f : Bool) (hg : g=true → j=true)
    (hs : (f || g)=true) : (f || j)=true := by
  rw [Bool.or_eq_true] at hs ⊢
  exact hs.imp_right hg

theorem settlement_weaker {a c x y : Nat} {avoid : Bool} (h : settle a c x y avoid=true) :
    settleAt a c x y avoid=true := by
  simp only [settle,settleAt] at h ⊢
  refine branch_weaker _ id ?_ h
  exact both_weaker id (either_weaker _ (count_weaker _))

theorem completion_weaker {a r : Nat} (h : complete a r=true) :
    completeAt a r=true := by
  simp only [complete,completeAt] at h ⊢
  refine branch_weaker _ ?_ ?_ h
  · exact both_weaker settlement_weaker settlement_weaker
  · exact settlement_weaker

theorem sub_weaker {go next : Job} (ih : ∀ a u h, go a u h=true → next a u h=true)
    {a k u h p : Nat} (hs : subcases go a k u h p=true) :
    subcases next a k u h p=true := by
  induction k generalizing u h p with
  | zero => exact hs
  | succ k ind =>
    rw [subcases] at hs ⊢
    simp only at hs ⊢
    refine branch_weaker _ id ?_ hs
    exact both_weaker (ih _ _ _) ind

theorem dfs_weaker (n a u h : Nat) (hs : dfs n a u h=true) :
    dfsAt n a u h=true := by
  induction n generalizing a u h with
  | zero => contradiction
  | succ n ih =>
    rw [dfs] at hs
    rw [dfsAt]
    simp only at hs ⊢
    refine branch_weaker _ id ?_ hs
    refine branch_weaker _ id ?_
    exact both_weaker (either_weaker _ completion_weaker) (sub_weaker ih)

theorem promote {d m : Nat} (h : Claim d m) : Counted d m := by
  unfold Counted
  unfold Claim at h
  generalize trail d m=w at *
  cases w with
  | seek n a u v => exact dfs_weaker n a u v h
  | rest n k a u v p => exact sub_weaker (dfs_weaker n) (a:=a) (u:=u) (k:=k) (h:=v) (p:=p) h

end Broadcast.Quarter
