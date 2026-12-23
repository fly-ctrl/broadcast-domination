import Broadcast.Exchange
import Broadcast.Four3
import Broadcast.Four4

set_option exponentiation.threshold 2048
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
set_option Elab.async false

namespace Broadcast.Packed
theorem first_motion : m1.Standard ∧ Full m1.wires big ∧ Mirror m1.wires := by decide +kernel
theorem second_motion : m2.Standard ∧ Full m2.wires big ∧ Mirror m2.wires := by decide +kernel

theorem first_three : m1.Pairs Broadcast.Four3.rows := by decide +kernel
theorem second_three : m2.Pairs Broadcast.Four3.rows := by decide +kernel
theorem first_four : m1.Pairs Broadcast.Four4.rows := by decide +kernel
theorem second_four : m2.Pairs Broadcast.Four4.rows := by decide +kernel
end Broadcast.Packed
