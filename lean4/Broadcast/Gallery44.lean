import Broadcast.Prototype
import Broadcast.Walk44

open Broadcast.Packed
namespace Broadcast.Four4
set_option exponentiation.threshold 2048
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option Elab.async false

open Grid
def fixedKeys : List ℕ := [key0,key5]
def examples : List Template := [
⟨key0,(0, 0),⟨false,false,true⟩⟩,
⟨key5,(0, 0),⟨false,false,false⟩⟩]
theorem forced : Determined fixedKeys laws=true := by decide +kernel
theorem shown : Gallery big fixedKeys (fun x => decide (res 10 3 x ∈ ({0} : Finset ℤ))) examples=true := by decide +kernel
theorem key_model {T : Set Pt} {p : Pt} (hd : photo big T p ∈ fixedKeys) :
    ∃ a s, Same big fixedKeys T (Grid.move a s model10) p :=
  gallery big_ball.bounded shown (by intro x; rw [cyclic10];exact decide_eq_true_iff) hd
end Broadcast.Four4
