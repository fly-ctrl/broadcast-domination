import Broadcast.Transfer4
import Broadcast.Links43
import Broadcast.Links44
namespace Broadcast
open Packed
set_option exponentiation.threshold 2048
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem Four4.aligned : Four4.links.all Swap.aligned = true := by decide +kernel
theorem Four3.aligned : Four3.links.all Swap.aligned = true := by decide +kernel
end Broadcast
