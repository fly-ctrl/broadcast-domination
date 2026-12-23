import Broadcast.Relabel

/-! Verification of the two permutations of signed payments.
Sorting is used only as a permutation, without assuming any order
or uniqueness of the gates. -/
namespace Broadcast.Packed

deriving instance DecidableEq for Gate

def Gate.relocate (w : Wiring) (g : Gate) : Gate := ⟨move g.on w,move g.off w,g.value⟩
def Gate.good (g : Gate) := (g.on &&& big == g.on && g.off &&& big == g.off)
def Gate.before (g h : Gate) : Bool :=
  if g.on == h.on then
    (if g.off == h.off then g.value ≤ h.value else g.off < h.off)
  else g.on < h.on

def weave : ℕ → List Gate → List Gate → List Gate
  | 0,x,y => x++y
  | _+1,[],y => y
  | _+1,x,[] => x
  | k+1,x::xs,y::ys => bif x.before y then x::weave k xs (y::ys)
                        else y::weave k (x::xs) ys

theorem weave_perm (k : ℕ) (x y : List Gate) : (weave k x y).Perm (x++y) := by
  induction k generalizing x y with
  | zero => simp [weave]
  | succ k ih =>
    cases x with
    | nil => simp [weave]
    | cons x xs =>
      cases y with
      | nil => simp [weave]
      | cons y ys =>
        rw [weave]
        cases x.before y
        · exact ((ih (x::xs) ys).cons y).trans List.perm_middle.symm
        · exact (ih xs (y::ys)).cons x

def interleave : ℕ → List Gate → List Gate
  | 0,L => L
  | _+1,[] => []
  | _+1,[x] => [x]
  | k+1,x::y::L =>
    let s := x::y::L
    let m := s.length/2
    weave s.length (interleave k (s.take m)) (interleave k (s.drop m))

theorem interleave_perm (k : ℕ) (L : List Gate) : (interleave k L).Perm L := by
  induction k generalizing L with
  | zero => simp [interleave]
  | succ k ih =>
    match L with
    | [] => simp [interleave]
    | [x] => simp [interleave]
    | x::y::L =>
      rw [interleave]
      exact (weave_perm _ _ _).trans (((ih _).append (ih _)).trans
        (List.Perm.of_eq (List.take_append_drop _ _)))

def arrange (L : List Gate) := interleave 12 L
def GateTest (w : Wiring) (L : List Gate) :=
  L.all Gate.good = true ∧ arrange (L.map (Gate.relocate w)) = arrange L

instance (w : Wiring) (L : List Gate) : Decidable (GateTest w L) :=
  by unfold GateTest; infer_instance

theorem GateTest.perm {w L} (h : GateTest w L) : (L.map (Gate.relocate w)).Perm L :=
  (interleave_perm 12 _).symm.trans ((List.Perm.of_eq h.2).trans (interleave_perm 12 _))

theorem Rel.masked {m n w} (h : Rel w m n) (hw : Full w big) (hs : Mirror w)
    {a b : ℕ} (ha : a ≼ₘ big) (hb : b ≼ₘ big) :
    n &&& move a w = move b w ↔ m &&& a = b := by
  have hr := h.meet (move_rel a hw.1)
  have ht := move_rel b hw.1
  constructor
  · intro he
    rw [he] at hr
    exact (hr.back hs).eq (ht.back hs) hw ((below_right _ _).trans ha) hb
  · intro he
    rw [he] at hr
    exact hr.eq ht hw ((below_right _ _).trans (hw.sub _)) (hw.sub _)

theorem Rel.fires {m n w} (h : Rel w m n) (hw : Full w big) (hs : Mirror w)
    {g : Gate} (hg : g.good = true) : (g.relocate w).fires n = g.fires m := by
  simp only [Gate.good,Bool.and_eq_true,beq_iff_eq,← sub_iff] at hg
  have hz : move 0 w = 0 := Rel.move_eq (fun i j _ => by simp) hw (zero_sub _)
  apply Bool.eq_iff_iff.mpr
  simp only [Gate.fires,Gate.relocate,Bool.and_eq_true,beq_iff_eq]
  exact and_congr (h.masked hw hs hg.1 hg.1)
    (by have := h.masked hw hs hg.2 (zero_sub _); rwa [hz] at this)

def Gate.payment (m : ℕ) (g : Gate) := bif g.fires m then g.value else 0

theorem cash_sum (m : ℕ) (L : List Gate) : cash m L = (L.map (Gate.payment m)).sum := by
  induction L with
  | nil => rfl
  | cons g L ih => cases he : g.fires m <;> simp [Gate.payment,cash,he,ih]

theorem GateTest.invariant {m n w L} (ht : GateTest w L) (h : Rel w m n)
    (hw : Full w big) (hs : Mirror w) : cash n L = cash m L := by
  rw [cash_sum,cash_sum,← (ht.perm.map (Gate.payment n)).sum_eq,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hg
  rw [Function.comp_apply,Gate.payment,Gate.payment,h.fires hw hs (List.all_eq_true.mp ht.1 g hg)]
  rfl

end Broadcast.Packed
