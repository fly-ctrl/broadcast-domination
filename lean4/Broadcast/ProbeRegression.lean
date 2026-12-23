import Broadcast.Probes
import Broadcast.OriginalModels
/-! A regression for the enlarged small-parameter range used in I.
In the original grid only two towers supply (3,-3). Its image under
the change of coordinates is (0,6). -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid.Index

theorem probe_regression :
    H 5 5 3 7 = 50 ∧ best 6 5 = 52 ∧ twist (3,-3) = (0,6) ∧
    Text.total 6 (form 5 5 3 7) (3,-3) = 4 ∧ ¬Covers 6 5 (form 5 5 3 7) := by
  let T := form 5 5 3 7
  have ha : ((5,0):Pt) ∈ T := ⟨1,0,by decide⟩
  have hb : ((2,-5):Pt) ∈ T := ⟨0,1,by decide⟩
  have hs : ∀ q∉({(5,0),(2,-5)}:Finset Pt), T.indicator (power 6 (3,-3)) q=0 := by
    intro q hq
    by_cases h : q∈T
    · rw [Set.indicator_of_mem h]
      obtain ⟨i,j,rfl⟩ := h
      rw [show U 5 5=(5,0) by decide,show V 3 7=(2,-5) by decide] at hq ⊢
      simp [power,dist,Prod.ext_iff] at hq ⊢
      by_contra hn
      have hj : 0≤j ∧ j≤1 := by omega
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> omega
    exact Set.indicator_of_notMem h _
  have he : rawSignal 6 T (3,-3)=4 := by
    rw [←(all_towers T 6 (3,-3)).2,tsum_eq_sum hs,sum_insert (by decide),
        sum_singleton,Set.indicator_of_mem ha,Set.indicator_of_mem hb]
    decide +kernel
  refine ⟨by decide,by decide,by decide,?_,?_⟩
  · rw [(Text.total_formula ..).2,he];norm_num
  intro h
  have hz : 5 ≤ rawSignal 6 T (3,-3) := (raw_iff.mp h) _
  omega

end Broadcast.Grid.Index
end
