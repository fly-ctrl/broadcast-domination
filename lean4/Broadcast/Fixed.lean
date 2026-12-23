import Broadcast.Gallery43
import Broadcast.Gallery44
import Broadcast.Gallery34
import Broadcast.TightThree
/-! A deterministic star determines the entire doubly periodic minimizer. -/
namespace Broadcast
open Grid Packed

def Grid.CopyOf (T U : Set Pt) := ∃ a s, T = Grid.move a s U

theorem Grid.CopyOf.optimal {T U : Set Pt} {t r : ℕ} (h : CopyOf T U)
    (ha : Minimizer t r U) : Minimizer t r T := by
  obtain ⟨a,s,rfl⟩ := h
  exact ha.move a s

theorem Grid.classify43 (T : Set Pt) : Minimizer 4 3 T ↔ CopyOf T model13 := by
  refine ⟨fun h => ?_,fun h => h.optimal best13⟩
  obtain ⟨p,hp,_⟩ := supplier h.2.1 (by decide) 0
  have ht := Four3.local_rules h
  have hh := (ht p hp).1
  rw [Four3.all_fixed] at hh
  obtain ⟨a,s,ha⟩ := Four3.key_model hh
  have hu := Four3.local_rules (best13.move a s)
  exact ⟨a,s,match_global big_ball Four3.forced (fun _ => Four3.walkable) ht
    (fun q hq => (hu q hq).2) hp ha⟩

theorem Four4.rigid {T : Set Pt} (h : Minimizer 4 4 T) {p : Pt} (hp : p ∈ T)
    (hk : photo big T p ∈ Four4.fixedKeys) : CopyOf T model10 := by
  obtain ⟨a,s,ha⟩ := Four4.key_model hk
  have hu := Four4.local_rules (best10.move a s)
  exact ⟨a,s,match_global big_ball Four4.forced (fun _ => Four4.walkable)
    (Four4.local_rules h) (fun q hq => (hu q hq).2) hp ha⟩

theorem D34.rigid {T : Set Pt} (h : Minimizer 3 4 T) {p : Pt} (hp : p ∈ T)
    (hk : photo medium T p ∈ D34.fixedKeys) : CopyOf T model6 := by
  obtain ⟨a,s,ha⟩ := D34.key_model hk
  have hu := D34.local_rules (best6.move a s)
  exact ⟨a,s,match_global medium_ball D34.forced (fun _ => D34.walkable)
    (D34.local_rules h) (fun q hq => (hu q hq).2) hp ha⟩

end Broadcast
