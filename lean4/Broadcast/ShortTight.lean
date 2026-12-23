import Broadcast.Stencil
import Broadcast.TightLoad
import Broadcast.Exact4
import Broadcast.Bonds43
import Broadcast.Bonds44
/-! Tight dual equations for arbitrary doubly periodic optima.
No period bounds, primitiveness, or alignment are assumed. -/
noncomputable section
namespace Broadcast
open Grid Packed

abbrev Grid.Minimizer (t r : ℕ) (T : Set Pt) :=
  DoublyPeriodic T ∧ Covers t r T ∧ density T = delta t r

def Packed.Constrained (M : ℕ) (L : List ℕ) (R : List Bond) (T : Set Pt) (p : Pt) :=
  photo M T p ∈ L ∧ Tracks M T p R

namespace Four3
def law : Discharge 4 3 720 9360 (fun X => problem.Tight (cluster X)) :=
  discharge4 valid aligned unrestricted (by decide +kernel)
theorem local_rules {T : Set Pt} (h : Minimizer 4 3 T) :
    ∀ p ∈ T, Constrained big finalKeys laws T p := by
  have ha : ∀ p ∈ T, problem.Tight (photo big T p) := by
    simp only [photo,snap_big]
    exact law.perfect h.1 h.2.1 (by rw [h.2.2,exact43]; norm_num)
  have hb := prune_all big_ball.bounded prune1 (spaced_centrally ha)
  have hh (p) (hp : p ∈ T) := read_of_hit collected (hb p hp)
  exact fun p hp => ⟨hh p hp, follow big_ball.bounded adjacent (fun _ _ => hh _)⟩
end Four3

namespace Four4
def law : Discharge 4 4 960 9600 (fun X => problem.Tight (cluster X)) :=
  discharge4 valid aligned unrestricted (by decide +kernel)
theorem local_rules {T : Set Pt} (h : Minimizer 4 4 T) :
    ∀ p ∈ T, Constrained big finalKeys laws T p := by
  have ha : ∀ p ∈ T, problem.Tight (photo big T p) := by
    simp only [photo,snap_big]
    exact law.perfect h.1 h.2.1 (by rw [h.2.2,exact44]; norm_num)
  have hb := prune_all big_ball.bounded prune1 (spaced_centrally ha)
  have hh (p) (hp : p ∈ T) := read_of_hit collected (hb p hp)
  exact fun p hp => ⟨hh p hp, follow big_ball.bounded adjacent (fun _ _ => hh _)⟩
end Four4

end Broadcast
end
