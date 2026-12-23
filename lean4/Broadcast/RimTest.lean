import Broadcast.Rim
/-! The finite receiver test for an oriented corner. -/
open Finset
namespace Broadcast.Board.Rim
open Grid

def validAt (h l b : Bool) (s i j : ℤ) :=
  decide (3 ≤ ∑ d ∈ near2, if core h l b s (i+d.1) (j+d.2) then power 3 0 d else 0)

def Check (h l b : Bool) (s : ℤ) : Prop :=
  ∀ i j : Fin 9, validAt h l b s i.val j.val=true

instance (h l b : Bool) (s : ℤ) : Decidable (Check h l b s) := by unfold Check; infer_instance

end Broadcast.Board.Rim
