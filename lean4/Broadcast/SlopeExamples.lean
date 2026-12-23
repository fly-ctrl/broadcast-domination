import Broadcast.Slope
/-! Concrete tests of the verified slope algorithm at the two
parameters used to compare the three optimization problems. -/
namespace Broadcast.Grid.Index

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option Elab.async false

theorem slope_eight : optimalPattern 8 8=(39,16) := by decide +kernel
theorem slope_nine : optimalPattern 9 9=(49,18) := by decide +kernel

end Broadcast.Grid.Index
