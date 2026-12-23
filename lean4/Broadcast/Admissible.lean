import Broadcast.Levels
namespace Broadcast.Board.EdgeCost
open Grid Branch
set_option maxHeartbeats 8000000
set_option Elab.async false

private theorem guard0 : interval (guardMask (1,0)) 13 0=true := by decide +kernel
private theorem guard1 : interval (guardMask (-1,0)) 13 0=true := by decide +kernel
private theorem guard2 : interval (guardMask (0,1)) 13 0=true := by decide +kernel
private theorem guard3 : interval (guardMask (0,-1)) 13 0=true := by decide +kernel
private theorem guard4 : interval (guardMask (1,1)) 13 0=true := by decide +kernel
private theorem guard5 : interval (guardMask (1,-1)) 13 0=true := by decide +kernel
private theorem guard6 : interval (guardMask (-1,1)) 13 0=true := by decide +kernel
private theorem guard7 : interval (guardMask (-1,-1)) 13 0=true := by decide +kernel

theorem guarded {z : Pt} (hz : Tagged z) (hne : z ≠ 0) : Checked z := by
  have h := mem_tags hz
  simp only [tags,border,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h.resolve_left hne with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact guard0
  · exact guard1
  · exact guard2
  · exact guard3
  · exact guard4
  · exact guard5
  · exact guard6
  · exact guard7

end Broadcast.Board.EdgeCost
