import Broadcast.Centers
import Broadcast.Gallery33
/-! §13. Rigidity of the three-class pattern and quantitative
stability on all broadcasts, with the radius and constant of the paper. -/
namespace Broadcast
open Grid Packed

namespace D33
variable {T : Set Pt} {o : Pt} {s : ℕ}

theorem locals (h : Within T o (s+20) fun p => Hit equality (photo medium T p)) :
    Within T o s (Constrained medium finalKeys laws T) := by
  have h₁ := filter_locally (s:=s+16) medium_ball prune1 h
  have h₂ := filter_locally (s:=s+12) medium_ball prune2 h₁
  have h₃ := filter_locally (s:=s+8) medium_ball prune3 h₂
  have hh := read_locally collected h₃
  have ha := follow_locally (s:=s+4) medium_ball adjacent hh
  have hb : Within T o (s+4) fun p => photo medium T p ∈ last := by
    intro p hp hd
    exact contains_possible (hh p hp (by omega))
      (strengthen medium_sub (ha p hp hd) zoomed) remaining
  have hc := follow_locally (s:=s) medium_ball adjacent_last hb
  exact fun p hp hd => ⟨hb p hp (by omega),hc p hp hd⟩

theorem local_rules (h : Minimizer 3 3 T) :
    ∀ p ∈ T, Constrained medium finalKeys laws T p :=
  fun p hp => locals (o:=p) (s:=0) (fun q hq _ => initial_tight h q hq) p hp (by simp [Grid.dist])

theorem nearby_loss (hc : Covers 3 3 T) (o : Pt) (ho : o ∈ exceptions T model17 s) :
    ∃ q ∈ defects T (Branch.star3 equality), Grid.dist o q ≤ s+28 := by
  by_contra! h
  have ht : Within T o (s+3*2) (Constrained medium finalKeys laws T) := by
    apply locals
    intro p hp hd
    by_contra hm
    have hh := h p ⟨hp,hm⟩
    omega
  obtain ⟨p,hp,hd⟩ := supplier hc (by decide) o
  have hh := (ht p hp (by omega)).1
  rw [all_fixed] at hh
  obtain ⟨a,u,ha⟩ := key_model hh
  have hu := local_rules (best17.move a u)
  exact ho ⟨_,⟨a,u,rfl⟩,match_ball medium_ball forced (fun _ => walkable) ht
    (fun q hq => (hu _ hq).2) ⟨p,hp,by omega,ha⟩⟩
end D33

namespace Grid

theorem classify33 (T : Set Pt) : Minimizer 3 3 T ↔ CopyOf T model17 := by
  refine ⟨fun h => ?_,fun h => h.optimal best17⟩
  obtain ⟨p,hp,_⟩ := supplier h.2.1 (by decide) 0
  have ht := D33.local_rules h
  have hh := (ht p hp).1
  rw [D33.all_fixed] at hh
  obtain ⟨a,s,ha⟩ := D33.key_model hh
  have hu := D33.local_rules (best17.move a s)
  exact ⟨a,s,match_global medium_ball D33.forced (fun _ => D33.walkable) ht
    (fun q hq => (hu q hq).2) hp ha⟩

theorem stability33 {T : Set Pt} (hc : Covers 3 3 T) (s : ℕ) :
    density (exceptions T model17 s) ≤ (diamond 0 (s+28)).card * 29952 *
      (17*density T/3-1) := by
  refine (D33.law.controls hc model17 s (s+28) (fun _ hh => D33.nearby_loss hh)).trans_eq ?_
  push_cast
  ring

end Grid
end Broadcast
