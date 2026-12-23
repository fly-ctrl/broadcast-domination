import Broadcast.RimSize
/-! Explicit phase witnesses for all 289 base lengths. -/
namespace Broadcast.Board.Rim
set_option maxHeartbeats 7500000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sizes : ∀ i j : Fin 17, test i.val j.val=true := by
  intro i
  fin_cases i <;> decide +kernel

theorem small {m n : ℕ} (hm : 16 ≤ m) (hm' : m ≤ 32)
    (hn : 16 ≤ n) (hn' : n ≤ 32) : ∃ h s, OK m n h s := by
  let i : Fin 17 := ⟨m-16,by omega⟩
  let j : Fin 17 := ⟨n-16,by omega⟩
  refine ⟨(choice i j).1,(choice i j).2,?_⟩
  have hh := sizes i j
  simp only [test,decide_eq_true_eq,show 16+i.val=m by dsimp [i];omega,
    show 16+j.val=n by dsimp [j];omega] at hh
  exact hh

end Broadcast.Board.Rim
