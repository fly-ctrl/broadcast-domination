import Broadcast.Prototype
import Broadcast.Walk34

open Broadcast.Packed
namespace Broadcast.D34
set_option exponentiation.threshold 2048
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option Elab.async false

open Grid
def fixedKeys : List ℕ := [key3,key6,key8,key9,key10,key11,key13,key16]
def examples : List Template := [
⟨key3,(0, 0),⟨true,true,false⟩⟩,
⟨key6,(0, 0),⟨true,false,false⟩⟩,
⟨key8,(0, 0),⟨false,true,false⟩⟩,
⟨key9,(0, 0),⟨false,false,false⟩⟩,
⟨key10,(0, 0),⟨false,false,true⟩⟩,
⟨key11,(0, 0),⟨false,true,true⟩⟩,
⟨key13,(0, 0),⟨true,false,true⟩⟩,
⟨key16,(0, 0),⟨true,true,true⟩⟩]
theorem forced : Determined fixedKeys laws=true := by decide +kernel
theorem shown : Gallery medium fixedKeys atSix examples=true := by decide +kernel
theorem key_model {T : Set Pt} {p : Pt} (hd : photo medium T p ∈ fixedKeys) :
    ∃ a s, Same medium fixedKeys T (Grid.move a s model6) p :=
  gallery medium_ball.bounded shown (fun _ => Iff.rfl) hd
end Broadcast.D34
