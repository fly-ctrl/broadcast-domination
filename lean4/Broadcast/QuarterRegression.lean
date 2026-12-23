import Broadcast.QuarterRefine
/-! The coarser leaf test checks even impossible sizes. These two
subtrees are concrete regressions: the coarse test rejects them,
whereas the count-aware version accepts them. Neither coarse
rejection supplies a counterexample to the board inequality. -/
namespace Broadcast.Quarter
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
theorem regression : (¬Claim 32 3150380478) ∧ (¬Claim 32 3150380479) ∧
    Counted 32 3150380478 ∧ Counted 32 3150380479 := by
  unfold Claim Counted
  decide +kernel
end Broadcast.Quarter
