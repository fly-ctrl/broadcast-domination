import Broadcast.PortData
/-! Kernel evaluator for a corner of the 16 by 16 square.
A digit occupies eleven bits, eleven digits per row. Variables
are encoded by the low bits of the corresponding digits. -/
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

def lowest (v : Nat) := v ⊕ₙ (v ∩ₙ (v -ₙ 1))
def score (a : Nat) := ((a *ₙ revFees) ⊳ 1056) ∩ₙ 2047
def signal (a : Nat) := ((a *ₙ kernelP) ⊳ 264) ∩ₙ (31 *ₙ ones)
def deficit (s : Nat) :=
  let w := 35 *ₙ ones -ₙ s
  w ∩ₙ (3 *ₙ ((w ⊳ 5) ∩ₙ ones))
def openBits (r : Nat) := ((31 *ₙ ones +ₙ r -ₙ outer) ⊳ 5) ∩ₙ ones
def useful (r : Nat) :=
  let r1 := ((3 *ₙ ones +ₙ r) ⊳ 2) ∩ₙ ones
  let r2 := (r ⊳ 1) ∩ₙ ones
  let r3 := r2 ∩ₙ r
  (((r1 *ₙ reach2 +ₙ r2 *ₙ reach1) ⊳ 264) ∩ₙ (31 *ₙ board)) +ₙ r3
def allowed (free r : Nat) :=
  (((512 +ₙ free) *ₙ board +ₙ useful r -ₙ fees) ⊳ 9) ∩ₙ board
def noWay (r avail : Nat) :=
  !(((31 *ₙ ones +ₙ r -ₙ outer -ₙ signal avail) ∩ₙ (32 *ₙ ones)) =ₙ 0)

def count (m : Nat) := m %ₙ 2047
def value (m : Nat) := Scale.read m tiers
def grant (h a : Nat) := Nat.div (value h) 32 -ₙ count (a ∩ₙ col6)
def earned (a y : Nat) := value (gateY a y ∩ₙ giveY a) -ₙ 32 *ₙ count y
def charged (a x : Nat) := value (gateX a ∩ₙ giveX x) -ₙ 32 *ₙ count (a ∩ₙ col6)

/-- At a completed placement x and y indicate minimal second-line
supplies at the last column and row of receivers. `avoid` is set
only if the outermost corner position must come from y alone. -/
def offered (x : Nat) : List Tap → Nat
  | [] => allKeys
  | t::ts => bif has x t.next then t.yes ∩ₙ offered x ts else offered x ts

def matched (a x : Nat) (avoid : Bool) :=
  let free := gateX a ∩ₙ offered x offers
  bif avoid then free ∩ₙ inN7 else free

def bySize (m lim : Nat) : Nat → Bool
  | 0 => Nat.ble (7905 +ₙ value (m ∩ₙ sizeAt 0)) lim
  | n+1 => Nat.ble (7905 +ₙ value (m ∩ₙ sizeAt (n+1))) (lim +ₙ 32 *ₙ (n+1)) && bySize m lim n

def settle (a c x y : Nat) (avoid : Bool) : Bool :=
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
      bySize m (d +ₙ extra) 8)

def complete (a r : Nat) : Bool :=
  let c := score a
  let nonzero := (3 *ₙ ones +ₙ r) ⊳ 2
  let x := nonzero ∩ₙ col7
  let y := nonzero ∩ₙ row7
  bif (r ∩ₙ (3 *ₙ center)) =ₙ center then
    settle a c x (y -ₙ center) false && settle a c (x -ₙ center) y true
  else settle a c x y false

def limit (a h : Nat) := 247 +ₙ grant h a
def expense (a r : Nat) := score a +ₙ count r
def prune (a r h : Nat) := Nat.ble (limit a h +ₙ 1) (expense a r)
def reduce (a u h r : Nat) := u ∩ₙ allowed (limit a h -ₙ expense a r) r
def choices (avail demand : Nat) :=
  bif demand =ₙ 0 then avail else avail ∩ₙ ((lowest demand *ₙ reach2) ⊳ 264)
def retain (h b : Nat) (take : Bool) :=
  bif (b ∩ₙ focus) =ₙ 0 then h else h ∩ₙ (bif take then onAt b else offAt b)

abbrev Job := Nat → Nat → Nat → Bool
def subcases (go : Job) (a : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,pool => pool =ₙ 0
  | n+1,u,h,pool =>
    bif pool =ₙ 0 then true else
    let b := lowest pool
    let v := u ⊕ₙ b
    go (a ∪ₙ b) v (retain h b true) &&
    subcases go a n v (retain h b false) (pool ⊕ₙ b)

def dfs : Nat → Job
  | 0,_,_,_ => false
  | n+1,a,u,h =>
    let r := deficit (signal a)
    bif prune a r h then true else
    let avail := reduce a u h r
    bif noWay r avail then true else
    let demand := openBits r
    (!(demand =ₙ 0) || complete a r) &&
      subcases (dfs n) a 81 avail h (choices avail demand)

end Broadcast.Quarter
