import Broadcast.CapFrame
import Broadcast.Check33
/-! The four-step interior uses the existing unrestricted branch
tree. Re-encode its costs and multiply transfers by 330. -/
namespace Broadcast.Board.EdgeCost
open Grid Branch

theorem deep_rows (X : Bits) :
    (problem 4 4).Costs X = ((start D33.bills D33.edges).Costs X).map (code 330) := by
  have ha : Supported (active 4 4) X := by
    intro i _
    have := pos_bound i
    rw [active,decide_eq_true_eq];omega
  have he : D33.bills = dirs.map (takeFee 0) := menu_eq (by simp [Tagged] : Tagged 0)
  change ((receivers 4 4).map (rowAt 4 4)).map (Row.read X) =
    ((D33.bills.map Fee.row).map (Row.read X)).map (code 330)
  rw [show receivers 4 4=dirs by rfl,he]
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i hi
  have ht : localTag 4 4 i = 0 := by
    have := dir_bound hi
    simp [localTag,show (4:ℤ) ≠ (pos i).1 by omega,show (4:ℤ) ≠ (pos i).2 by omega]
  simp only [rowAt,ht,Row.read,trimRow,trim_read ha]
  rfl

theorem code_total (L : List ℕ) (h : 0 ∉ L.map (code 330)) :
    0 ∉ L ∧ (L.map (code 330)).sum + L.length*329 = L.sum*330 := by
  induction L with
  | nil => simp
  | cons n l ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    have hn : n ≠ 0 := by intro he; subst n; exact h.1 rfl
    have he : code 330 n=(n-1)*330+1 := by rw [code,beq_eq_false_iff_ne.mpr hn];rfl
    obtain ⟨h₁,h₂⟩ := ih h.2
    simp only [List.mem_cons,not_or,List.map_cons,List.sum_cons,List.length_cons,he]
    exact ⟨⟨Ne.symm hn,h₁⟩,by omega⟩

theorem deep_goal (X : Bits) (hx : X 0=true) : (problem 4 4).Goal (cap 4 4) X := by
  have hw : (start D33.bills D33.edges).Well := by
    intro r hr
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hr
    exact List.all_eq_true.mp D33.node_bounds _ hf
  have hg : (start D33.bills D33.edges).Goal (169728+13) X := by
    apply (State.step_goal (i:=0)).mp
    rw [hx]
    exact D33.branch_proof.root (State.step_well hw 0 true) _
  have ha : Supported (active 4 4) X := by
    intro i _
    have := pos_bound i
    rw [active,decide_eq_true_eq];omega
  have hl : ((start D33.bills D33.edges).Costs X).length=13 := by
    simp only [State.Costs,start,List.length_map]
    rfl
  have hxy := beyond (v:=Xaxis) (by decide) (le_refl 4)
  have hyx := beyond (v:=Yaxis) (by decide) (le_refl 4)
  unfold State.Goal
  rw [deep_rows]
  intro h
  obtain ⟨hn,hs⟩ := code_total _ h
  specialize hg hn
  rw [hl] at hs
  change ((start D33.bills D33.edges).Costs X).sum + pay X (D33.edges.map Edge.send)
    ≤ 169728+13 + pay X (D33.edges.map Edge.recv) at hg
  change _ + pay X (gates _ _ _ _) ≤ 56010253 + pay X (gates _ _ _ _)
  rw [gates_read ha,gates_read ha,hxy.1,hxy.2,hyx.1,hyx.2, show pay X []=0 by rfl]
  omega

theorem priced_deep {d : Frame} (hd : Capped d 4 4) : Priced d :=
  fun _ hX hx => cost_goal hd hX hx (deep_goal _ hx)

end Broadcast.Board.EdgeCost
