import Broadcast.CornerData
/-! The mask at a site in an inward-oriented quadrant. For each axis
an orientation may be changed whenever the site is at least six steps
from both boundaries. Coordinates are signed to handle off-board offsets. -/
namespace Broadcast.Board.Rim
open Grid

def signed (b : Bool) (x : ℤ) : ℤ := if b then x else -x
def base (m : ℕ) (b : Bool) : ℤ := if b then 0 else m-1
def inward (m : ℕ) (b : Bool) (x : ℤ) := signed b (x-base m b)
def bulk (s : ℤ) := decide (s=0 ∨ s=3 ∨ s=10)
def side (mask : ℕ) (s : ℤ) := mask.testBit s.toNat

def core (h l b : Bool) (s i j : ℤ) : Bool :=
  if i < 0 ∨ j < 0 then false
  else if i < 6 ∧ j < 6 then
    ((block h l b)[(s%17).toNat]?.getD 0).testBit (6*i+j).toNat
  else
    let r := (s+signed l i-4*signed b j)%17
    bulk r || (i == 0 && side (vert h l) r) || (j == 0 && side (hor h b) r)

def phase (m n : ℕ) (l b : Bool) (s : ℤ) : ℤ := s+base m l-4*base n b

def patch (m n : ℕ) (h l b : Bool) (s x y : ℤ) :=
  core h l b (phase m n l b s) (inward m l x) (inward n b y)

def tile (m n : ℕ) (h : Bool) (s x y : ℤ) :=
  patch m n h (decide (x<8)) (decide (y<8)) s x y

theorem signed_twice (b : Bool) (x : ℤ) : signed b (signed b x)=x := by cases b <;> simp [signed]

theorem shift (m : ℕ) (b : Bool) (x d : ℤ) :
    inward m b (x+signed b d) = inward m b x+d := by
  cases b <;> simp [inward,signed] <;> ring

theorem inside (m : ℕ) (b : Bool) (x : ℤ) (h : 0 ≤ x ∧ x < m) :
    0 ≤ inward m b x ∧ inward m b x < m := by
  cases b <;> simp [inward,base,signed] <;> omega

theorem away (m : ℕ) (hm : 16 ≤ m) (x : ℤ) :
    inward m (decide (x<8)) x ≤ (m:ℤ)-9 := by
  simp [inward,base,signed];split <;> omega

theorem flat (m n : ℕ) (l b : Bool) (s x y : ℤ) :
    phase m n l b s+signed l (inward m l x)-4*signed b (inward n b y)=s+x-4*y := by
  unfold phase inward
  rw [signed_twice,signed_twice];ring

variable {m n : ℕ} {h l b : Bool} {s x y : ℤ}

theorem far_x (hx : 6 ≤ inward m l x) : patch m n h l b s x y =
    if inward n b y < 0 then false else
    bulk ((s+x-4*y)%17) || (inward n b y == 0 && side (hor h b) ((s+x-4*y)%17)) := by
  have he : (inward m l x == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp [patch,core,show ¬inward m l x < 0 by omega,show ¬inward m l x < 6 by omega,
    he,flat]

theorem far_y (hy : 6 ≤ inward n b y) : patch m n h l b s x y =
    if inward m l x < 0 then false else
    bulk ((s+x-4*y)%17) || (inward m l x == 0 && side (vert h l) ((s+x-4*y)%17)) := by
  have he : (inward n b y == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp [patch,core,show ¬inward n b y < 0 by omega,show ¬inward n b y < 6 by omega,
    he,flat]

theorem change_side (hm : 16 ≤ m) (hx : inward m l x ≤ (m:ℤ)-7)
    (he : decide (x<8) ≠ l) : 6 ≤ inward m l x ∧ 6 ≤ inward m (decide (x<8)) x := by
  cases l <;> simp [inward,base,signed] at * <;> split_ifs <;> omega

theorem local_patch (hm : 16 ≤ m) (hn : 16 ≤ n) (hx : inward m l x ≤ (m:ℤ)-7)
    (hy : inward n b y ≤ (n:ℤ)-7) : tile m n h s x y = patch m n h l b s x y := by
  calc
    _ = patch m n h l (decide (y<8)) s x y := by
      by_cases he : decide (x<8)=l
      · rw [tile,he]
      obtain ⟨ha,hb⟩ := change_side hm hx he
      rw [tile,far_x hb,far_x ha]
    _ = _ := by
      by_cases he : decide (y<8)=b
      · rw [he]
      obtain ⟨ha,hb⟩ := change_side hn hy he
      rw [far_y hb,far_y ha]

end Broadcast.Board.Rim
