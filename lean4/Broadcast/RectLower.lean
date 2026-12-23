import Broadcast.EdgeCount
import Broadcast.RectUpper
import Broadcast.Depth00
import Broadcast.Depth10
import Broadcast.Depth20
import Broadcast.Depth30
import Broadcast.Depth40
import Broadcast.Depth11
import Broadcast.Depth21
import Broadcast.Depth31
import Broadcast.Depth41
import Broadcast.Depth22
import Broadcast.Depth32
import Broadcast.Depth42
import Broadcast.Depth33
import Broadcast.Depth43
/-! Certified rectangular bounds. The level-16 exact minimum is
a separate assertion, not inferred from the general lower bound. -/
namespace Broadcast.Board
namespace EdgeCost
theorem near_tasks {a b : ℤ} (hb : 0 ≤ b) (hl : b ≤ a) (ha : a ≤ 4) (hu : b ≤ 3) :
    task a b := by
  have h : 0 ≤ a := by omega
  interval_cases b <;> interval_cases a <;> try omega
  · exact depth00
  · exact depth10
  · exact depth20
  · exact depth30
  · exact depth40
  · exact depth11
  · exact depth21
  · exact depth31
  · exact depth41
  · exact depth22
  · exact depth32
  · exact depth42
  · exact depth33
  · exact depth43

theorem everywhere : ∀ d, Regular d → Priced d := by
  apply normalize
  intro d hd
  have hc : Capped d (min d.L 4) (min d.B 4) := ⟨hd,rfl,rfl⟩
  obtain ⟨_,_,hb,hl,ha⟩ := margins hc
  by_cases hh : min d.B 4 ≤ 3
  · exact priced_cap hc (near_tasks hb hl ha hh)
  exact priced_deep ⟨hd,by omega,by omega⟩

end EdgeCost

theorem lower_C {m n : ℕ} (hm : 8 ≤ m) (hn : 8 ≤ n) :
    (30*m*n+27*m+27*n+24+169)/170 ≤ gamma 3 3 m n := by
  obtain ⟨S,hS,he⟩ := realized m n
  have h := EdgeCost.tower_bound EdgeCost.everywhere hm hn hS
  rw [he] at h
  omega

theorem rectangles_C {m n : ℕ} (hm : 16 ≤ m) (hn : 16 ≤ n) :
    (30*m*n+27*m+27*n+24+169)/170 ≤ gamma 3 3 m n ∧
    gamma 3 3 m n ≤ (3*m*n+6*m+6*n)/17-2 :=
  ⟨lower_C (by omega) (by omega),upper_C hm hn⟩

theorem bounds16 : 51 ≤ gamma 3 3 16 16 ∧ gamma 3 3 16 16 ≤ 53 :=
  ⟨lower_C (m:=16) (n:=16) (by decide) (by decide),square16.1⟩

end Broadcast.Board
