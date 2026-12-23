import Broadcast.Twin
import Broadcast.Align33

namespace Broadcast.Board.EdgeCost
open Grid Branch

def stepOf (v p : Pt) : ℤ := v.1 * p.1 + v.2 * p.2

def Endpoints (v : Pt) (a : Extra) : Bool :=
  a.link.aligned && a.link.recv.tests.contains (0,true) &&
    decide (0 ≤ a.src ∧ a.src ≤ 3 ∧ 0 ≤ a.dst ∧ a.dst ≤ 3) &&
    a.dst == a.src + stepOf v (pos a.link.dir)

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem base_endpoints :
    D33.edges.all (fun e => e.recv.tests.contains (0,true))=true := by decide +kernel

private theorem ep0 : (wall (1,0)).all (Endpoints (1,0))=true := by decide +kernel
private theorem ep1 : (wall (-1,0)).all (Endpoints (-1,0))=true := by decide +kernel
private theorem ep2 : (wall (0,1)).all (Endpoints (0,1))=true := by decide +kernel
private theorem ep3 : (wall (0,-1)).all (Endpoints (0,-1))=true := by decide +kernel

theorem endpoints {v : Pt} (hv : v ∈ sides) {a : Extra} (ha : a ∈ wall v) :
    a.link.aligned=true ∧ (0,true) ∈ a.link.recv.tests ∧
    (0 ≤ a.src ∧ a.src ≤ 3 ∧ 0 ≤ a.dst ∧ a.dst ≤ 3) ∧
    a.dst = a.src + stepOf v (pos a.link.dir) := by
  have h : (wall v).all (Endpoints v)=true := by
    simp only [sides,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact ep0
    · exact ep1
    · exact ep2
    · exact ep3
  have he := List.all_eq_true.mp h _ ha
  simp only [Endpoints,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq,beq_iff_eq] at he
  exact ⟨he.1.1.1,he.1.1.2,he.1.2,he.2⟩

theorem beyond {v : Pt} (hv : v ∈ sides) {d : ℤ} (hd : 4 ≤ d) :
    outList v d=[] ∧ inList v d=[] := by
  have h (e : Extra) (he : e ∈ wall v) := (endpoints hv he).2.2.1
  have hs : (wall v).filter (fun a => a.src == d)=[] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    have := h e he; simp; omega
  have ht : (wall v).filter (fun a => a.dst == d)=[] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    have := h e he; simp; omega
  simp [outList,inList,hs,ht]

end Broadcast.Board.EdgeCost
