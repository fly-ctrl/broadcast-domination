import Broadcast.Receiver
import Broadcast.Payments

/-! Match a finite certificate to the actual grid by checking coordinate
relations, including the two ends of every transfer. -/
namespace Broadcast.Branch
open Grid

def locations : List Pt := [
  (0,0),(-1,0),(0,-1),(0,1),(1,0),
  (-2,0),(-1,-1),(-1,1),(0,-2),(0,2),(1,-1),(1,1),(2,0),
  (-3,0),(-2,-1),(-2,1),(-1,-2),(-1,2),(0,-3),(0,3),(1,-2),(1,2),(2,-1),(2,1),(3,0),
  (-4,0),(-3,-1),(-3,1),(-2,-2),(-2,2),(-1,-3),(-1,3),(0,-4),(0,4),(1,-3),(1,3),
  (2,-2),(2,2),(3,-1),(3,1),(4,0)]

def pos (i : ℕ) : Pt := locations[i]?.getD 0

def bits (X : Config) : Bits := fun i => X (pos i)

@[simp] theorem bits_zero (X : Config) : bits X 0 = X 0 := rfl

theorem local_signal (X : Config) : localSig 3 near2 X = sig3 (bits X) := by
  let L := (List.range 13).map pos
  have he : near2 = L.toFinset := by decide +kernel
  have hn : L.Nodup := by decide +kernel
  rw [localSig, he, List.sum_toFinset _ hn]
  have hl : L = [(0,0),(-1,0),(0,-1),(0,1),(1,0),(-2,0),(-1,-1),(-1,1),
      (0,-2),(0,2),(1,-1),(1,1),(2,0)] := rfl
  rw [hl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,← add_assoc]
  have cond' (b : Bool) (x y : ℕ) : (bif b then x else y) = (if b then x else y) := by cases b <;> rfl
  simp only [sig3,contribution,cond']
  rfl

def aligned (d : Pt) : List Nat → List Nat → Bool
  | [],[] => true
  | i::is,j::js => (pos i == -d+pos j) && aligned d is js
  | _,_ => false

theorem aligned_read {d : Pt} {ks js : List Nat} (h : aligned d ks js = true)
    (X : Config) (t : Tree) :
    t.eval (bits X) ks = t.eval (bits (view X (-d))) js := by
  induction t generalizing ks js with
  | leaf => rfl
  | fork n l r il ir =>
    cases ks <;> cases js <;> simp [aligned] at h
    · rfl
    · rw [Tree.eval,Tree.eval,il h.2,ir h.2]
      simp [view,bits,h.1]
      rfl

def Fee.aligned (b : Fee) := Branch.aligned (pos b.dest) b.row.keys b.args
def Fee.bill (b : Fee) : Bill := ⟨pos b.dest, fun X => b.charge (bits X)⟩

theorem Fee.aligned_read {b : Fee} (h : b.aligned = true) (X : Config) :
    b.row.read (bits X) = b.raw (bits (view X (-pos b.dest))) :=
  Branch.aligned_read h X b.row.cost

def links (d : Pt) (i j : Nat × Bool) : Bool :=
  (i.2 == j.2) && (pos i.1 == -d+pos j.1)

def Edge.aligned (e : Edge) : Bool :=
  e.send.weight == e.recv.weight &&
  e.send.tests.contains (0,true) &&
  e.recv.tests.all (fun i => e.send.tests.any (links (pos e.dir) i)) &&
  e.send.tests.all (fun j => e.recv.tests.any (fun i => links (pos e.dir) i j))

def Edge.bill (e : Edge) : Bill := ⟨pos e.dir, fun X => e.send.read (bits X)⟩

theorem Edge.aligned_read {e : Edge} (h : e.aligned = true) (X : Config) :
    e.bill.amount (view X (-e.bill.dir)) = e.recv.read (bits X) := by
  simp only [aligned,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true,links] at h
  have hm : e.send.matches (bits (view X (-pos e.dir))) = e.recv.matches (bits X) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Gate.matches,List.all_eq_true,beq_iff_eq,bits,view]
    constructor
    · intro a i hi
      obtain ⟨j,hj,hf,hl⟩ := h.1.2 _ hi
      rw [hf,hl]
      exact a _ hj
    · intro a j hj
      obtain ⟨i,hi,hf,hl⟩ := h.2 _ hj
      rw [← hf,← hl]
      exact a _ hi
  simp only [bill,Gate.read,hm,h.1.1.1]

theorem Edge.away {e : Edge} (h : e.aligned = true) {X : Config} (hx : X 0 = false) :
    e.bill.amount X = 0 := by
  have hm : (0,true) ∈ e.send.tests := by
    simp only [aligned,Bool.and_eq_true,List.contains_iff_mem] at h
    exact h.1.1.2
  have hn : e.send.matches (bits X) = false := by
    by_contra! hh
    have h' := List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hh :
      e.send.tests.all (fun b => bits X b.1 == b.2) = true) _ hm
    simp [hx] at h'
  simp [bill,Gate.read,hn]

theorem chunks {L : List Edge} (n : ℕ)
    (hl : (L.take n).all Edge.aligned = true) (hr : (L.drop n).all Edge.aligned = true) :
    L.all Edge.aligned = true := by
  have h := List.all_append (xs := L.take n) (ys := L.drop n) (f := Edge.aligned)
  rw [List.take_append_drop,hl,hr] at h
  exact h

end Broadcast.Branch
