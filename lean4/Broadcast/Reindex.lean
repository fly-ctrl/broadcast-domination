import Broadcast.Levels
/-! Change of coordinates. Only two involutions are needed. -/
namespace Broadcast.Board.EdgeCost
open Grid Branch

def twist (g : Bool) (v : Pt) : Pt := bif g then (v.2,v.1) else (-v.1,v.2)

@[simp] theorem twist_twist (g : Bool) (p : Pt) : twist g (twist g p)=p := by
  cases g <;> simp [twist]
@[simp] theorem twist_zero (g : Bool) : twist g 0 = 0 := by
  cases g <;> simp [twist]
@[simp] theorem twist_neg (g : Bool) (p : Pt) : twist g (-p) = - twist g p := by
  cases g <;> rfl
@[simp] theorem twist_add (g : Bool) (p q : Pt) :
    twist g (p+q) = twist g p + twist g q := by
  cases g <;> ext <;> simp [twist,add_comm]

theorem twist_view (g : Bool) (X : Config) (p : Pt) :
    view (X ∘ twist g) (twist g p) = (view X p) ∘ twist g := by
  funext i
  simp [view]

def wiring (g : Bool) : List ℕ :=
  bif g then
    [0,2,1,4,3,8,6,10,5,12,7,11,9,18,16,20,14,22,13,24,15,23,17,21,19,32,30,34,28,36,26,38,25,40,27,39,29,37,31,35,33]
  else
    [0,4,2,3,1,12,10,11,8,9,6,7,5,24,22,23,20,21,18,19,16,17,14,15,13,40,38,39,36,37,34,35,32,33,30,31,28,29,26,27,25]
def wire (g : Bool) (i : ℕ) := (wiring g)[i]?.getD 0

theorem wire_pos (g : Bool) (i : ℕ) : pos (wire g i)=twist g (pos i) := by
  by_cases hi : i<41
  · have ha : ∀ a : Bool, ∀ j : Fin 41, pos (wire a j.val)=twist a (pos j.val) := by
      decide +kernel
    exact ha g ⟨i,hi⟩
  have h₁ : (wiring g)[i]?=none :=
    List.getElem?_eq_none (by rw [show (wiring g).length=41 by cases g <;> rfl]; omega)
  have h₂ : locations[i]?=none := List.getElem?_eq_none (show 41 ≤ i by omega)
  rw [wire,h₁,show pos i = 0 by rw [pos,h₂]; rfl]
  exact (twist_zero g).symm

theorem dirs_perm (g : Bool) : (dirs.map (wire g)).Perm dirs := by
  apply List.isPerm_iff.mp
  cases g <;> decide +kernel
theorem wire_dir {i : ℕ} (hi : i ∈ dirs) (g : Bool) : wire g i ∈ dirs :=
  (dirs_perm g).mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩)

theorem wire_bit (X : Config) (g : Bool) (i : ℕ) :
    bits (X ∘ twist g) i = bits X (wire g i) := by simp [bits, wire_pos]

theorem eval_map (t : Tree) (ks : List ℕ) (X : Bits) (f : ℕ → ℕ) :
    t.eval X (ks.map f) = t.eval (X ∘ f) ks := by
  induction t generalizing ks with
  | leaf => rfl
  | fork n l r il ir =>
    cases ks with
    | nil => rfl
    | cons i ks => simp [Tree.eval,il,ir]

/-- Check the right decision tree once the left side is known. -/
def fixed (no yes val : ℕ) : Tree → List ℕ → Bool
  | .leaf n,_ => n == val
  | .fork _ _ _,[] => 0 == val
  | .fork _ l r,i::is =>
    bif no.testBit i then fixed no yes val l is else
    bif yes.testBit i then fixed no yes val r is else
    fixed no yes val l is && fixed no yes val r is

def Follows (X : Bits) (m : ℕ) (v : Bool) := ∀ i, m.testBit i = true → X i = v
theorem Follows.extend {X : Bits} {m i : ℕ} {v : Bool} (h : Follows X m v)
    (he : X i=v) : Follows X (m ||| 2^i) v := by
  intro j hj
  rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
  rcases hj with hj|rfl
  · exact h _ hj
  · exact he

theorem fixed_ok {X : Bits} {no yes val : ℕ} (hn : Follows X no false)
    (hy : Follows X yes true) (t : Tree) (ks : List ℕ) (h : fixed no yes val t ks=true) :
    t.eval X ks = val := by
  induction t generalizing ks with
  | leaf => exact beq_iff_eq.mp h
  | fork n l r il ir =>
    cases ks with
    | nil => exact beq_iff_eq.mp h
    | cons i ks =>
      rw [fixed] at h
      rw [Tree.eval]
      cases hi : no.testBit i
      · rw [hi,Bool.cond_false] at h
        cases hj : yes.testBit i
        · rw [hj,Bool.cond_false,Bool.and_eq_true] at h
          split
          · exact ir _ h.2
          · exact il _ h.1
        · rw [hj,Bool.cond_true] at h
          rw [if_pos (hy _ hj)]
          exact ir _ h
      · rw [hi,Bool.cond_true] at h
        rw [hn _ hi,if_neg (by decide)]
        exact il _ h

def matchesTree (t : Tree) (ks : List ℕ) : Tree → List ℕ → ℕ → ℕ → Bool
  | .leaf n,_,no,yes => fixed no yes n t ks
  | .fork _ _ _,[],no,yes => fixed no yes 0 t ks
  | .fork _ l r,i::is,no,yes =>
    matchesTree t ks l is (no ||| 2^i) yes && matchesTree t ks r is no (yes ||| 2^i)

theorem matches_ok (X : Bits) (t : Tree) (ks : List ℕ) (u : Tree) (js : List ℕ)
    {no yes : ℕ} (hn : Follows X no false) (hy : Follows X yes true)
    (h : matchesTree t ks u js no yes=true) : t.eval X ks = u.eval X js := by
  induction u generalizing js no yes with
  | leaf n => exact fixed_ok (val:=n) hn hy t ks h
  | fork n l r il ir =>
    cases js with
    | nil => exact fixed_ok (val:=0) hn hy t ks h
    | cons i js =>
      rw [matchesTree,Bool.and_eq_true] at h
      rw [Tree.eval]
      cases hi : X i
      · exact il _ (hn.extend hi) hy h.1
      · exact ir _ hn (hy.extend hi) h.2

def sameFee (g : Bool) (z : Pt) (i : ℕ) : Bool :=
  let a := takeFee z i
  let b := takeFee (twist g z) (wire g i)
  matchesTree b.row.cost (b.args.map (wire g)) a.row.cost a.args 0 0

theorem raw_eq (g : Bool) (z : Pt) (i : ℕ) (X : Config) (he : sameFee g z i=true) :
    (takeFee (twist g z) (wire g i)).raw (bits (X ∘ twist g)) =
      (takeFee z i).raw (bits X) := by
  have H (v : Bool) : Follows (bits X) 0 v := by simp [Follows]
  have h := matches_ok (bits X) _ _ _ _ (H false) (H true) he
  rw [eval_map] at h
  rw [show bits (X ∘ twist g) = bits X ∘ wire g from funext (wire_bit X g)]
  exact h

end Broadcast.Board.EdgeCost
