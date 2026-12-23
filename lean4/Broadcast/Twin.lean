import Broadcast.Reindex
/-! Permuting the transfers under a reflection or a coordinate swap.
No assumption on the ordering, multiplicity or consistency of guard tests. -/
namespace Broadcast.Board.EdgeCost
open Grid Branch

def mark (v : Bool) : List (ℕ × Bool) → ℕ
  | [] => 0
  | (i,b)::L => bif b==v then (2^i ||| mark v L) else mark v L

theorem mark_mem (v : Bool) (i : ℕ) (L : List (ℕ × Bool)) :
    (mark v L).testBit i=true ↔ (i,v) ∈ L := by
  induction L with
  | nil => simp [mark]
  | cons a L ih =>
    obtain ⟨j,b⟩ := a
    by_cases hb : b=v
    · subst b
      simp [mark,Nat.testBit_or,Nat.testBit_two_pow,ih,eq_comm (a:=j)]
    have hv : v ≠ b := Ne.symm hb
    rw [mark,beq_eq_false_iff_ne.mpr hb,Bool.cond_false]
    simp [hv,ih]

def rewire (g : Bool) (L : List (ℕ × Bool)) := L.map (fun b => (wire g b.1,b.2))
def twin (g : Bool) (a b : Gate) : Bool :=
  let L := rewire g b.tests
  a.weight == b.weight &&
    mark false a.tests == mark false L &&
    mark true a.tests == mark true L

theorem twin_read {g : Bool} {a b : Gate} (ht : twin g a b=true) (X : Config) :
    b.read (bits (X ∘ twist g)) = a.read (bits X) := by
  simp only [twin,Bool.and_eq_true,beq_iff_eq] at ht
  have hm (v : Bool) : mark v a.tests = mark v (rewire g b.tests) := by
    cases v
    · exact ht.1.2
    · exact ht.2
  have he (i : ℕ) (v : Bool) : (i,v) ∈ a.tests ↔ (i,v) ∈ rewire g b.tests := by
    rw [←mark_mem,←mark_mem,hm]
  have htst : b.matches (bits (X ∘ twist g)) = a.matches (bits X) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Gate.matches,List.all_eq_true,beq_iff_eq,wire_bit]
    constructor
    · rintro h ⟨i,v⟩ hmem
      obtain ⟨j,hj,hh⟩ := List.mem_map.mp ((he i v).mp hmem)
      cases hh
      exact h _ hj
    · rintro h ⟨j,v⟩ hj
      exact h (wire g j,v) ((he _ _).mpr (List.mem_map.mpr ⟨(j,v),hj,rfl⟩))
  rw [Gate.read,Gate.read,htst,ht.1.1]

def twinLink (g : Bool) (a b : Extra) :=
  a.src == b.src && a.dst == b.dst &&
  twin g a.link.send b.link.send && twin g a.link.recv b.link.recv

def paired (g : Bool) : List ℕ → List Extra → List Extra → Bool
  | [],L,R => L.isEmpty && R.isEmpty
  | _::_,[],_ => false
  | i::is,a::L,R =>
    match R[i]? with
    | none => false
    | some b => twinLink g a b && paired g is L (R.eraseIdx i)

def atDepth (send : Bool) (X : Bits) (d : ℤ) (a : Extra) : ℕ :=
  bif send then bif a.src==d then a.link.send.read X else 0
  else bif a.dst==d then a.link.recv.read X else 0

def amount (send : Bool) (X : Bits) (d : ℤ) (L : List Extra) :=
  (L.map (atDepth send X d)).sum

theorem paired_amount {g : Bool} {M : List ℕ} {L R : List Extra} (he : paired g M L R=true)
    (send : Bool) (X : Config) (d : ℤ) :
    amount send (bits (X ∘ twist g)) d R = amount send (bits X) d L := by
  induction M generalizing L R with
  | nil =>
    simp [paired,List.isEmpty_iff] at he
    simp [he,amount]
  | cons i M ih =>
    cases L with
    | nil => simp [paired] at he
    | cons a L =>
      by_cases hi : i<R.length
      · rw [paired,List.getElem?_eq_getElem hi] at he
        simp only [Bool.and_eq_true,twinLink,beq_iff_eq] at he
        have ha : atDepth send (bits (X ∘ twist g)) d R[i]=atDepth send (bits X) d a := by
          rw [atDepth,atDepth,he.1.1.1.1,he.1.1.1.2,
            twin_read he.1.1.2 X,twin_read he.1.2 X]
        unfold amount
        rw [← ((List.getElem_cons_eraseIdx_perm hi).map _).sum_eq]
        simp only [List.map_cons,List.sum_cons,ha]
        exact congrArg (_ + ·) (ih he.2)
      · rw [paired,List.getElem?_eq_none (Nat.le_of_not_lt hi)] at he
        contradiction

def original := D33.edges.map (fun e => Extra.mk 0 0 e)

theorem base_in (X : Bits) :
    amount false X 0 original = pay X (D33.edges.map Edge.recv) := by
  simp [amount,original,pay,List.map_map,Function.comp_def,atDepth]
theorem base_out (X : Bits) :
    amount true X 0 original = pay X (D33.edges.map Edge.send) := by
  simp [amount,original,pay,List.map_map,Function.comp_def,atDepth]
theorem extra_in (X : Bits) (v : Pt) (d : ℤ) :
    amount false X d (wall v) = pay X (inList v d) := by
  unfold inList
  induction wall v with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons]
    cases he : a.dst==d <;> simp [amount,pay,atDepth,he] at * <;> exact ih
theorem extra_out (X : Bits) (v : Pt) (d : ℤ) :
    amount true X d (wall v) = pay X (outList v d) := by
  unfold outList
  induction wall v with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons]
    cases he : a.src==d <;> simp [amount,pay,atDepth,he] at * <;> exact ih

end Broadcast.Board.EdgeCost
