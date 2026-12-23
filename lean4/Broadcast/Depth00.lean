import Broadcast.EdgeState

namespace Broadcast.Board.EdgeCost

set_option maxHeartbeats 7000000
set_option maxRecDepth 6000
theorem depth00 : task 0 0 :=
  verified (xs:=activeKeys 0 0) (by decide +kernel)

end Broadcast.Board.EdgeCost
