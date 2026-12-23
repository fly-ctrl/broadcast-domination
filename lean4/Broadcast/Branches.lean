/-!
A kernel-executable certificate language for bounded local inequalities.
An arbitrary function Nat → Bool assigns the bits. No exhaustiveness,
independence of variables, or correctness of supplied node bounds is assumed.
-/
namespace Broadcast.Branch
abbrev Bits := Nat → Bool

/-- Code zero means locally impossible. Other codes are one plus a cost.
An internal bound must dominate *both* child bounds. -/
inductive Tree where
  | leaf (code : Nat)
  | fork (bound : Nat) (no yes : Tree)

namespace Tree

def top : Tree → Nat
  | .leaf n => n
  | .fork n _ _ => n

def valid : Tree → Bool
  | .leaf _ => true
  | .fork n l r => l.top ≤ n && r.top ≤ n && l.valid && r.valid

def eval (X : Bits) : Tree → List Nat → Nat
  | .leaf n, _ => n
  | .fork _ l r, i::is => if X i then r.eval X is else l.eval X is
  | .fork _ _ _, [] => 0

theorem eval_le {d : Tree} (hd : d.valid = true) (X : Bits) (ks : List Nat) :
    d.eval X ks ≤ d.top := by
  induction d generalizing ks with
  | leaf n => simp [eval,top]
  | fork n l r hl hr =>
    simp [valid] at hd
    cases ks with
    | nil => simp [eval]
    | cons k ks =>
      simp only [eval,top]
      split
      · exact Nat.le_trans (hr hd.2 _) hd.1.1.2
      · exact Nat.le_trans (hl hd.1.2 _) hd.1.1.1

end Tree

structure Row where
  keys : List Nat
  cost : Tree

def Row.read (X : Bits) (b : Row) := b.cost.eval X b.keys

def Row.cut (i : Nat) (v : Bool) (b : Row) : Row :=
  match b.keys, b.cost with
  | k :: ks, .fork _ l r => if k == i then ⟨ks, if v then r else l⟩ else b
  | _, _ => b

theorem Row.cut_read (i : Nat) (X : Bits) (b : Row) :
    (b.cut i (X i)).read X = b.read X := by
  rcases b with ⟨_|⟨k,ks⟩,d⟩
  · cases d <;> rfl
  cases d with
  | leaf => rfl
  | fork =>
    by_cases h : k = i
    · subst k; cases e : X i <;> simp [cut,read,Tree.eval,e]
    · simp [cut,h]

theorem Row.cut_valid (i : Nat) (v : Bool) (b : Row) (h : b.cost.valid = true) :
    (b.cut i v).cost.valid = true := by
  rcases b with ⟨_|⟨k,ks⟩,d⟩
  · cases d <;> exact h
  cases d with
  | leaf => exact h
  | fork =>
    by_cases he : k = i
    · subst k
      simp [Tree.valid] at h
      cases v <;> simp [cut,h.2,h.1.2]
    · simpa [cut,he] using h

/-- A nonnegative amount payable when all the indicated bits agree. -/
structure Gate where
  tests : List (Nat × Bool)
  weight : Nat

def Gate.matches (X : Bits) (g : Gate) :=
  g.tests.all (fun b => X b.1 == b.2)

def Gate.read (X : Bits) (g : Gate) := bif g.matches X then g.weight else 0

def Gate.cut (i : Nat) (v : Bool) (g : Gate) : Option Gate :=
  match g.tests with
  | [] => some g
  | (k,w)::ks => if k == i then
       if w == v then some ⟨ks,g.weight⟩ else none
     else some g

def pay (X : Bits) (L : List Gate) := (L.map (Gate.read X)).sum

theorem pay_cut (i : Nat) (X : Bits) (L : List Gate) :
    pay X (L.filterMap (Gate.cut i (X i))) = pay X L := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    rcases g with ⟨_|⟨⟨k,w⟩,ks⟩,c⟩
    · simp only [pay,List.filterMap_cons, Gate.cut, List.map_cons,List.sum_cons] at *
      rw [ih]
    by_cases he : k = i
    · subst k
      cases hv : X i <;> cases w <;>
        simp [pay,hv,Gate.cut,Gate.read,Gate.matches] at ih ⊢ <;> simp [ih]
    · simp only [pay,List.filterMap_cons,Gate.cut,beq_eq_false_iff_ne.mpr he,
        Bool.false_eq_true,↓reduceIte,List.map_cons,List.sum_cons] at *
      rw [ih]

def possible : List Gate → Nat
  | [] => 0
  | g::gs => g.weight + possible gs

def required : List Gate → Nat
  | [] => 0
  | g::gs => if g.tests.isEmpty then g.weight + required gs else required gs

theorem pay_le (X : Bits) (L : List Gate) : pay X L ≤ possible L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons g L ih =>
    change g.read X + pay X L ≤ g.weight + possible L
    exact Nat.add_le_add (by unfold Gate.read; cases g.matches X <;> simp) ih

theorem le_pay (X : Bits) (L : List Gate) : required L ≤ pay X L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons g L ih =>
    change required (g::L) ≤ g.read X + pay X L
    rw [required]
    split
    next h =>
      have hg : g.read X = g.weight := by simp [Gate.read,Gate.matches,List.isEmpty_iff.mp h]
      omega
    · omega

structure State where
  rows : List Row
  debit : List Gate
  credit : List Gate

namespace State

def step (i : Nat) (v : Bool) (s : State) : State :=
  ⟨s.rows.map (Row.cut i v),s.debit.filterMap (Gate.cut i v),s.credit.filterMap (Gate.cut i v)⟩

def Well (s : State) := ∀ b ∈ s.rows, b.cost.valid = true
def Costs (s : State) (X : Bits) := s.rows.map (Row.read X)
def Goal (W : Nat) (s : State) (X : Bits) : Prop :=
  0 ∉ s.Costs X → (s.Costs X).sum + pay X s.debit ≤ W + pay X s.credit

theorem step_well {s : State} (h : s.Well) (i : Nat) (v : Bool) : (s.step i v).Well := by
  intro b hb
  obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hb
  exact b'.cut_valid _ _ (h _ hb')

theorem step_goal {s : State} {i W : Nat} {X : Bits} :
    (s.step i (X i)).Goal W X ↔ s.Goal W X := by
  have he : (s.step i (X i)).Costs X = s.Costs X := by
    simp [Costs,step, List.map_map, Function.comp_def, Row.cut_read]
  rw [Goal,he,Goal]
  simp only [step,pay_cut]

def bound : List Row → Nat
  | [] => 0
  | b::bs => b.cost.top + bound bs

def impossible : List Row → Bool
  | [] => false
  | b::bs => b.cost.top == 0 || impossible bs

theorem eval_bound {L : List Row} (h : ∀ b ∈ L, b.cost.valid = true) (X : Bits) :
    (L.map (Row.read X)).sum ≤ bound L ∧
    (impossible L = true → 0 ∈ L.map (Row.read X)) := by
  induction L with
  | nil => simp [impossible]
  | cons b L ih =>
    have hb := Tree.eval_le (h b (by simp)) X b.keys
    have hb' : b.read X ≤ b.cost.top := hb
    obtain ⟨he,hi⟩ := ih fun b' h' => h b' (by simp [h'])
    rw [List.map_cons,List.sum_cons,bound]
    refine ⟨Nat.add_le_add hb he,?_⟩
    simp only [impossible,Bool.or_eq_true, beq_iff_eq,List.mem_cons]
    rintro (h'|h')
    · left; omega
    · right; exact hi h'

def done (W : Nat) (s : State) : Bool :=
  impossible s.rows || bound s.rows + possible s.debit ≤ W + required s.credit

theorem done_goal {W : Nat} {s : State} (h : s.Well) (hd : s.done W = true) (X : Bits) :
    s.Goal W X := by
  intro hz
  obtain ⟨hu,hi⟩ := eval_bound h X
  simp only [done,Bool.or_eq_true,decide_eq_true_eq] at hd
  rcases hd with hp|hp
  · exact (hz (hi hp)).elim
  exact Nat.le_trans (Nat.add_le_add hu (pay_le X _)) (Nat.le_trans hp (Nat.add_le_add_left (le_pay X _) _))

def verify (W : Nat) : Nat → Nat → State → Bool
  | 0,_,s => s.done W
  | k+1,i,s => s.done W ||
      (verify W k (i+1) (s.step i false) && verify W k (i+1) (s.step i true))

theorem sound {W k i : Nat} {s : State} (h : s.Well) (hv : s.verify W k i = true)
    (X : Bits) : s.Goal W X := by
  induction k generalizing i s with
  | zero => exact done_goal h hv X
  | succ k ih =>
    simp only [verify, Bool.or_eq_true, Bool.and_eq_true] at hv
    rcases hv with hd|⟨hn,hy⟩
    · exact done_goal h hd X
    apply (step_goal (i := i)).mp
    cases X i
    · exact ih (step_well h _ _) hn
    · exact ih (step_well h _ _) hy

end State
end Broadcast.Branch

namespace Broadcast.Branch

/-- The row is indexed in tower coordinates. The same tests in receiver
coordinates are encoded by args. -/
structure Fee where
  dest : Nat
  args : List Nat
  row : Row

structure Edge where
  dir : Nat
  send : Gate
  recv : Gate

def start (b : List Fee) (f : List Edge) : State :=
  ⟨b.map (·.row), f.map (·.send), f.map (·.recv)⟩

def state0 (b : List Fee) (f : List Edge) : State := (start b f).step 0 true

/-- A certified subtree does not need to correspond to a particular depth.
Children must use opposite values of exactly the same bit. -/
def path (s : State) : Nat → Nat → State
  | 0,_ => s
  | k+1,m => (path s k (m/2)).step (k+1) (m%2 == 1)

def Full (W : Nat) (s : State) (d m : Nat) : Prop :=
  (path s d m).Well → ∀ X, (path s d m).Goal W X

theorem check {W : Nat} {s : State} {d m : Nat}
    (h : (path s d m).verify W (40-d) (d+1) = true) : Full W s d m :=
  fun hw X => State.sound hw h X

theorem glue {W : Nat} {s : State} (d m : Nat)
    (h0 : Full W s (d+1) (2*m)) (h1 : Full W s (d+1) (2*m+1)) :
    Full W s d m := by
  have e0 : path s (d+1) (2*m) = (path s d m).step (d+1) false := by
    rw [path,show 2*m / 2 = m by omega, show 2*m % 2 = 0 by omega]
    rfl
  have e1 : path s (d+1) (2*m+1) = (path s d m).step (d+1) true := by
    rw [path,show (2*m+1) / 2 = m by omega, show (2*m+1) % 2 = 1 by omega]
    rfl
  unfold Full at h0 h1
  rw [e0] at h0
  rw [e1] at h1
  intro h X
  apply (State.step_goal (i := d+1)).mp
  cases X (d+1)
  · exact h0 (State.step_well h _ _) X
  · exact h1 (State.step_well h _ _) X

theorem Full.root {W : Nat} {s : State} (h : Full W s 0 0) :
    s.Well → ∀ X, s.Goal W X := h

end Broadcast.Branch
