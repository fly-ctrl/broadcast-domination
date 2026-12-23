import Broadcast.Gates
import Broadcast.Links44
open Broadcast.Packed
namespace Broadcast.Four4
set_option exponentiation.threshold 2048
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
set_option Elab.async false

theorem debit1 : GateTest m1.wires debit := by decide +kernel
theorem bonus1 : GateTest m1.wires bonus := by decide +kernel
theorem debit2 : GateTest m2.wires debit := by decide +kernel
theorem bonus2 : GateTest m2.wires bonus := by decide +kernel
end Broadcast.Four4
