import Broadcast.Bridge
import Broadcast.D34

open Broadcast.Branch
namespace Broadcast.D34
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option Elab.async false

theorem receiver_alignment : bills.all Fee.aligned = true := by decide +kernel

theorem flow_alignment : edges.all Edge.aligned = true := by
  apply chunks 32
  · decide +kernel
  apply chunks 32
  · decide +kernel
  apply chunks 32
  · decide +kernel
  apply chunks 32
  · decide +kernel
  apply chunks 32
  · decide +kernel
  apply chunks 32
  · decide +kernel
  apply chunks 32
  · decide +kernel
  apply chunks 32
  · decide +kernel
  apply chunks 32
  · decide +kernel
  apply chunks 32
  · decide +kernel
  apply chunks 32
  · decide +kernel
  apply chunks 32
  · decide +kernel
  apply chunks 32
  · decide +kernel
  apply chunks 32
  · decide +kernel
  apply chunks 32
  · decide +kernel
  apply chunks 32
  · decide +kernel
  decide +kernel

end Broadcast.D34
