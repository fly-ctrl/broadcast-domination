/-! A table of arbitrary discounts, represented by characteristic
vectors. More possible matches can only increase the rating.
Cyclic orientations exchange the two sides of a quarter. -/
namespace Broadcast.Quarter
set_option autoImplicit false

inductive Scale where
  | tier (n : Nat)
  | cut (x : Nat) (l r : Scale)

def Scale.read (v : Nat) : Scale → Nat
  | .tier n => n
  | .cut x l r => bif Nat.ble v x then l.read v else r.read v

def Scale.bounded (lo hi : Nat) : Scale → Bool
  | .tier n => Nat.ble lo n && Nat.ble n hi
  | .cut _ l r => l.bounded lo hi && r.bounded lo hi

def Scale.top : Scale → Nat
  | .tier n => n
  | .cut _ _ r => r.top

def Scale.sorted : Scale → Bool
  | .tier _ => true
  | .cut _ l r => l.sorted && r.sorted && r.bounded l.top r.top

/-- A test on a single tower of the shared strip. `next` uses
the receiving corner's chart. The previous corner looks up either
one of its 81 bits or a bit in its second exterior row. -/
structure Tap where
  next : Nat
  prev : Nat
  second : Bool
  yes : Nat
  no : Nat

def Tap.see (t : Tap) (b : Bool) : Nat := bif b then t.yes else t.no
def has (a b : Nat) : Bool := !(Nat.beq (Nat.land a b) 0)

def screen (all : Nat) (test : Tap → Bool) : List Tap → Nat
  | [] => all
  | t::ts => Nat.land (t.see (test t)) (screen all test ts)

def gazeX (a : Nat) (t : Tap) : Bool := has a t.next
def gazeY (a y : Nat) (t : Tap) : Bool := has (bif t.second then y else a) t.prev

end Broadcast.Quarter
