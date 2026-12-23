import Broadcast.Prototype
import Broadcast.Walk33

open Broadcast.Packed
namespace Broadcast.D33
set_option exponentiation.threshold 2048
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option Elab.async false

open Grid
def fixedKeys : List ℕ := [key2,key4,key5,key7,key8,key11,key13,key15,key16,key17,key19,key21]
def examples : List Template := [
⟨key2,(0, 0),⟨false,true,true⟩⟩,
⟨key4,(0, 0),⟨false,true,false⟩⟩,
⟨key5,(0, 0),⟨false,false,false⟩⟩,
⟨key7,(10, 0),⟨false,false,false⟩⟩,
⟨key8,(0, 0),⟨false,false,true⟩⟩,
⟨key11,(10, 0),⟨false,false,true⟩⟩,
⟨key13,(0, 0),⟨true,true,true⟩⟩,
⟨key15,(10, 0),⟨true,false,false⟩⟩,
⟨key16,(0, 0),⟨true,false,false⟩⟩,
⟨key17,(0, 0),⟨true,false,true⟩⟩,
⟨key19,(0, 0),⟨true,true,false⟩⟩,
⟨key21,(10, 0),⟨true,false,true⟩⟩]
theorem forced : Determined fixedKeys laws=true := by decide +kernel
theorem shown : Gallery medium fixedKeys (fun x => decide (res 17 4 x ∈ ({0,3,10} : Finset ℤ))) examples=true := by decide +kernel
theorem key_model {T : Set Pt} {p : Pt} (hd : photo medium T p ∈ fixedKeys) :
    ∃ a s, Same medium fixedKeys T (Grid.move a s model17) p :=
  gallery medium_ball.bounded shown (fun _ => decide_eq_true_iff) hd
theorem all_fixed : finalKeys = fixedKeys := by decide +kernel
end Broadcast.D33
