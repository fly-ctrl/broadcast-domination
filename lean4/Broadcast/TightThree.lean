import Broadcast.Walk34
/-! Zero loss on every tower of an optimal periodic cell. -/
noncomputable section
namespace Broadcast
open Grid Packed Branch

namespace D33
def law : Discharge 3 3 29952 169728 (star3 equality) :=
  discharge3 (W:=169728) (by decide) receiver_alignment node_bounds flow_alignment pay_proof stamped_proof

theorem initial_tight {T : Set Pt} (h : Minimizer 3 3 T) :
    ∀ p ∈ T, Hit equality (photo medium T p) :=
  law.perfect h.1 h.2.1 (by rw [h.2.2,exact33]; norm_num)
end D33

namespace D34
def law : Discharge 3 4 10080 45360 (star3 equality) :=
  discharge3 (W:=45360) (by decide) receiver_alignment node_bounds flow_alignment pay_proof stamped_proof

theorem initial_tight {T : Set Pt} (h : Minimizer 3 4 T) :
    ∀ p ∈ T, Hit equality (photo medium T p) :=
  law.perfect h.1 h.2.1 (by rw [h.2.2,exact34]; norm_num)

theorem local_rules {T : Set Pt} (h : Minimizer 3 4 T) :
    ∀ p ∈ T, Constrained medium finalKeys laws T p := by
  have hu := filter_all medium_sub prune2 (filter_all medium_sub prune1 (initial_tight h))
  have hh (p) (hp : p ∈ T) := read_of_hit collected (hu p hp)
  intro p hp
  exact ⟨hh p hp,strengthen medium_sub (follow medium_sub adjacent (fun _ _ => hh _)) zoomed⟩

end D34
end Broadcast
end
