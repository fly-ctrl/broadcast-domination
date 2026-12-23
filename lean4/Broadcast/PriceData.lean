import Broadcast.Fields
/-! A small override dictionary. Values need not be sorted or unique
for soundness, since only the returned amounts will be certified. -/
namespace Broadcast.Packed

inductive Dict where
  | empty
  | step (key val : Nat) (l r : Dict)

def Dict.atKey (m deflt : Nat) : Dict → Nat
  | .empty => deflt
  | .step k v l r =>
    bif m == k then v else
      if m < k then l.atKey m deflt else r.atKey m deflt

structure Row where
  id : Nat
  amt : Nat
  pos : Nat
  exceptions : Dict

structure Scale where
  r : Nat
  factor : Nat
  unit : Nat

def Scale.base (a : Scale) (d : Row) (s : Nat) :=
  a.factor * (a.unit*d.amt*(s-a.r)/s)

def Scale.fee (a : Scale) (d : Row) (m s : Nat) :=
  if s ≤ a.r then 0 else
  if s ≤ 5 then d.exceptions.atKey m (a.base d s)
  else a.base d s

def units : List Nat := [486,414,402,342,318,270,234,186,162,102,90,18]

def Scale.checkOne (a : Scale) (d : Row) (m s : Nat) : Bool :=
  !m.testBit d.id ||
    (a.fee d m s ≤ a.base d 6 && (s == 5 ||
       units.all (fun i => m.testBit i || a.fee d m s ≤ a.fee d (m ||| 2^i) 5)))

def Scale.debit (a : Scale) (m s : Nat) : List Row → Nat
  | [] => 0
  | d::L => (bif m.testBit d.id then a.fee d m s else 0) + a.debit m s L

def Scale.review (a : Scale) (L : List Row) (m s : Nat) : Bool :=
  s ≤ a.r || (L.all (fun d => a.checkOne d m s) && a.debit m s L ≤ 240*(s-a.r))

end Broadcast.Packed
