import Broadcast.EdgeFrame
import Broadcast.TwinData
import Broadcast.BalanceData
/-! The local charge plus the net transfer is invariant under changes
of frame. A signed difference is used, never truncated subtraction. -/
namespace Broadcast.Board.EdgeCost
open Grid Branch

def baseNet (X : Config) : ℤ :=
  (amount true (bits X) 0 original:ℤ) - amount false (bits X) 0 original
def wallNet (v : Pt) (h : ℤ) (X : Config) : ℤ :=
  (amount true (bits X) h (wall v):ℤ) - amount false (bits X) h (wall v)
def net (d : Frame) (X : Config) : ℤ :=
  baseNet X * 330 + wallNet Xaxis d.L X + wallNet (-Xaxis) d.R X +
    wallNet Yaxis d.B X + wallNet (-Yaxis) d.U X

theorem net_base (X : Config) :
    baseNet X = (pay (bits X) (D33.edges.map Edge.send):ℤ) -
      pay (bits X) (D33.edges.map Edge.recv) := by rw [baseNet,base_out,base_in]

theorem net_wall (v : Pt) (h : ℤ) (X : Config) :
    wallNet v h X = (pay (bits X) (outList v h):ℤ) -
      pay (bits X) (inList v h) := by rw [wallNet,extra_out,extra_in]

theorem net_far {v : Pt} (hv : v ∈ sides) {h : ℤ} (hh : 4 ≤ h) (X : Config) :
    wallNet v h X=0 := by
  simp [net_wall,(beyond hv hh).1,(beyond hv hh).2,pay]

theorem net_cap {v : Pt} (hv : v ∈ sides) (h : ℤ) (X : Config) :
    wallNet v h X = wallNet v (min h 4) X := by
  rcases le_total h 4 with h'|h'
  · rw [min_eq_left h']
  · rw [min_eq_right h',net_far hv h',net_far hv (by decide : (4:ℤ) ≤ 4)]

theorem turn_wall (g : Bool) (X : Config) (v : Pt) (hv : v ∈ sides) (h : ℤ) :
    wallNet v h (X ∘ twist g) = wallNet (twist g v) h X := by
  have hh : twist g v ∈ sides := by
    simp only [sides,List.mem_cons,List.not_mem_nil,or_false] at hv
    cases g <;> rcases hv with rfl|rfl|rfl|rfl <;> decide
  have he (s : Bool) := wall_sym s g X hh h
  simp only [twist_twist] at he
  rw [wallNet,wallNet,he,he]

theorem turn_net (g : Bool) (d : Frame) (X : Config) :
    net (turn g d) (X ∘ twist g) = net d X := by
  rw [net,net,baseNet,orig_sym,orig_sym,baseNet,
    turn_wall g X Xaxis (by decide),turn_wall g X (-Xaxis) (by decide),
    turn_wall g X Yaxis (by decide),turn_wall g X (-Yaxis) (by decide)]
  cases g
  · rw [show twist false Xaxis= -Xaxis by decide,show twist false (-Xaxis)=Xaxis by decide,
      show twist false Yaxis=Yaxis by decide,show twist false (-Yaxis) = -Yaxis by decide]
    simp only [turn,cond_false]; omega
  · rw [show twist true Xaxis=Yaxis by decide,show twist true (-Xaxis)= -Yaxis by decide,
      show twist true Yaxis=Xaxis by decide,show twist true (-Yaxis) = -Xaxis by decide]
    simp only [turn,cond_true]; omega

def Priced (d : Frame) := ∀ X, FitsBoard d X → X 0=true →
  (outlay d X:ℤ) + net d X ≤ (budget:ℤ)

theorem unturn {d : Frame} (g : Bool) (h : Priced (turn g d)) : Priced d := by
  intro X hX hx
  have ht := h _ (turn_fits hX g) (by simp [hx])
  rwa [turn_outlay,turn_net] at ht

def Normal (d : Frame) := Regular d ∧ d.L ≤ d.R ∧ d.B ≤ d.U ∧ d.B ≤ d.L

theorem normalize (h : ∀ d, Normal d → Priced d) :
    ∀ d, Regular d → Priced d := by
  have both (d : Frame) (hd : Regular d) (h₁ : d.L ≤ d.R) (h₂ : d.B ≤ d.U) : Priced d := by
    rcases le_total d.B d.L with hv|hv
    · exact h _ ⟨hd,h₁,h₂,hv⟩
    · exact unturn true (h _ ⟨turn_regular hd true,h₂,h₁,hv⟩)
  have first (d : Frame) (hd : Regular d) (h₁ : d.L ≤ d.R) : Priced d := by
    rcases le_total d.B d.U with hv|hv
    · exact both d hd h₁ hv
    exact unturn true (unturn false (both _ (turn_regular (turn_regular hd true) false) hv h₁))
  intro d hd
  rcases le_total d.L d.R with hv|hv
  · exact first d hd hv
  exact unturn false (first _ (turn_regular hd false) hv)

end Broadcast.Board.EdgeCost
