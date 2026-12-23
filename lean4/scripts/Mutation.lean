import Broadcast.Square
/- Test sensitivity of the finite theorem to a single transfer. -/
namespace Control
open Broadcast.Board
def changed : List (Site 16 16) := (2,0)::towers.tail
def repeated : List (Site 16 16) := (6,0)::towers.tail
set_option maxHeartbeats 8000000
theorem transfer : changed.length=53 ∧ changed.Nodup ∧ received 3 changed (0,0)=2 ∧
    ¬Valid 3 3 changed := by
  unfold Valid
  decide +kernel
theorem duplicate : repeated.length=53 ∧ ¬repeated.Nodup ∧ ¬Valid 3 3 repeated := by
  unfold Valid
  decide +kernel
#print axioms transfer
#print axioms duplicate
end Control
