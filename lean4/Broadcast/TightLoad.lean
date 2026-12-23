import Broadcast.Dual
import Broadcast.Snap
import Broadcast.Settle4

/-! Turn the two certificate formats into the same discharging law.
At strength three only equality of the central tower is used. -/
noncomputable section
namespace Broadcast.Branch
open Grid

def star3 (A : Packed.Dict) (X : Config) := Packed.Hit A (Packed.snap Packed.medium X)

theorem tight_load {L : List Fee} {E : List Edge} {K r W : ℕ} {A : Packed.Dict}
    (hw : 0 < W) (ha : L.all Fee.aligned = true)
    (hb : L.all (fun b => b.row.cost.valid) = true)
    (he : E.all Edge.aligned = true) (hp : Adequate L r K)
    (hc : Stamped A (W + L.length) (state0 L E) 0 0)
    (X : Config) (hs : Supplied 3 r near2 X) (hx : X 0=true)
    (ht : got (L.map Fee.bill) X + paid (E.map Edge.bill) X = W + got (E.map Edge.bill) X) :
    star3 A X := by
  have hv : (start L E).Well := by
    intro b h
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    exact List.all_eq_true.mp hb f hf
  have hh := (hc.root (State.step_well hv 0 true) (bits X)).2
  rcases hh with hg|hg
  · have hu : (start L E).Goal (W+L.length-1) (bits X) := by
      apply (State.step_goal (i:=0)).mp
      rw [bits_zero,hx]
      exact hg
    obtain ⟨h₀,hv⟩ := fee_count (fee_at ha hp hs hx)
    specialize hu h₀
    change ((L.map Fee.row).map (Row.read (bits X))).sum + pay (bits X) (E.map Edge.send)
      ≤ W + L.length - 1 + pay (bits X) (E.map Edge.recv) at hu
    rw [hv] at hu
    rw [transfer_bill,reverse_bill he] at ht
    omega
  · rw [Packed.prefix_eq hx] at hg
    exact hg

def discharge3 {L : List Fee} {E : List Edge} {K r W : ℕ} {A : Packed.Dict}
    (hw : 0 < W) (ha : L.all Fee.aligned = true)
    (hb : L.all (fun b => b.row.cost.valid) = true)
    (he : E.all Edge.aligned = true) (hp : Adequate L r K)
    (hc : Stamped A (W + L.length) (state0 L E) 0 0) :
    Discharge 3 r K W (star3 A) := by
  refine ⟨near2,near2_complete,L.map Fee.bill,E.map Edge.bill,?_,
    dual_load ha hb he hp hc.full,tight_load hw ha hb he hp hc⟩
  intro X h
  rw [local_signal] at h
  rw [charge_bill]
  exact (hp _ h).1

end Broadcast.Branch
namespace Broadcast.Packed
open Grid

def discharge4 {P : Problem} {E : List Swap} (hv : P.Valid) (ha : E.all Swap.aligned=true)
    (hu : P.Universal (E.map Swap.send) (E.map Swap.recv)) (hb : P.target ≤ 240*44) :
    Discharge 4 P.a.r (240*P.a.r) (Scale.budget P) (fun X => P.Tight (cluster X)) :=
  ⟨vicinity,vicinity_complete,P.rows.map P.a.bill,E.map Swap.bill,pay_residual hv,
    fun X hs => (load hv ha hu X hs).1,
    fun X hs hx ht => (load hv ha hu X hs).2 hx ht hb⟩

end Broadcast.Packed
end
