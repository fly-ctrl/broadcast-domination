import Broadcast.Rates
/-! A single oriented tower, with distances a,b to its left and
bottom sides. Four represents any distance at least four. All other
outside cells may safely be ignored in this local problem. -/
namespace Broadcast.Board.EdgeCost
open Grid Branch

def dirs := List.range 13
def Xaxis : Pt := (1,0)
def Yaxis : Pt := (0,1)
def takeFee (z : Pt) (i : ℕ) : Fee :=
  (menu z)[i]?.getD ⟨i,[],⟨[],.leaf 0⟩⟩
def scale (z : Pt) : ℕ := if z == 0 then 330 else 1
def budget : ℕ := 169728*330
def localTag (a b : ℤ) (i : ℕ) : Pt :=
  (if a=(pos i).1 then 1 else 0, if b=(pos i).2 then 1 else 0)
def receivers (a b : ℤ) :=
  dirs.filter fun i => decide ((pos i).1 ≤ a ∧ (pos i).2 ≤ b)
def active (a b : ℤ) (i : ℕ) :=
  decide (0 ≤ a+(pos i).1 ∧ 0 ≤ b+(pos i).2)

def outList (v : Pt) (d : ℤ) :=
  ((wall v).filter (fun e => e.src == d)).map (fun e => e.link.send)
def inList (v : Pt) (d : ℤ) :=
  ((wall v).filter (fun e => e.dst == d)).map (fun e => e.link.recv)

def code (f n : ℕ) := bif n == 0 then 0 else (n-1)*f+1
def trimTree (u : Bits) (f : ℕ) : Tree → List ℕ → Tree
  | .leaf n,_ => .leaf (code f n)
  | .fork _ _ _,[] => .leaf 0
  | .fork n l r,i::ks =>
    bif u i then .fork (code f n) (trimTree u f l ks) (trimTree u f r ks)
    else trimTree u f l ks

def trimRow (u : Bits) (f : ℕ) (r : Row) : Row :=
  ⟨r.keys.filter u,trimTree u f r.cost r.keys⟩
def trimGate (u : Bits) (f : ℕ) (g : Gate) : Option Gate :=
  bif g.tests.all (fun z => u z.1 || !z.2) then
    some ⟨g.tests.filter (fun z => u z.1),g.weight*f⟩
  else none

def gates (u : Bits) (E L J : List Gate) :=
  E.filterMap (trimGate u 330) ++ L.filterMap (trimGate u 1) ++ J.filterMap (trimGate u 1)

def rowAt (a b : ℤ) (i : ℕ) :=
  let z := localTag a b i
  trimRow (active a b) (scale z) (takeFee z i).row

def problem (a b : ℤ) : State :=
  ⟨(receivers a b).map (rowAt a b),
   gates (active a b) (D33.edges.map Edge.send) (outList Xaxis a) (outList Yaxis b),
   gates (active a b) (D33.edges.map Edge.recv) (inList Xaxis a) (inList Yaxis b)⟩

def cap (a b : ℤ) := budget+(receivers a b).length
def activeKeys (a b : ℤ) := (List.range' 1 40).filter (active a b)
def startAt (a b : ℤ) := (problem a b).step 0 true

def verify (W : ℕ) : List ℕ → State → Bool
  | [],s => s.done W
  | i::xs,s => s.done W || (verify W xs (s.step i false) && verify W xs (s.step i true))

def Proved (W : ℕ) (s : State) := s.Well → ∀ X, s.Goal W X

theorem join {s : State} {W : ℕ} (i : ℕ)
    (l : Proved W (s.step i false)) (r : Proved W (s.step i true)) : Proved W s := by
  intro hw X
  apply (State.step_goal (i:=i)).mp
  cases X i
  · exact l (State.step_well hw _ _) X
  · exact r (State.step_well hw _ _) X

theorem verified {s : State} {W : ℕ} {xs : List ℕ} (h : verify W xs s=true) :
    Proved W s := by
  induction xs generalizing s with
  | nil => exact fun hw => State.done_goal hw h
  | cons i l ih =>
    rw [verify,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with hd|⟨h₁,h₂⟩
    · exact fun hw => State.done_goal hw hd
    · exact join i (ih h₁) (ih h₂)

def task (a b : ℤ) := Proved (cap a b) (startAt a b)

end Broadcast.Board.EdgeCost
