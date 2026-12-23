import Broadcast.WalkTable
import Broadcast.Bonds43

open Broadcast.Packed
namespace Broadcast.Four3
set_option exponentiation.threshold 2048
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option Elab.async false

def journeys : List (ℕ × List (ℕ × ℕ)) := [
(key0,[(504, 888), (504, 750), (504, 888), (504, 642), (504, 750), (504, 504), (504, 642), (504, 642), (504, 642), (504, 750), (504, 504), (504, 504), (504, 504), (504, 642), (504, 642), (504, 642), (504, 366), (504, 504), (504, 504), (504, 504), (504, 504), (504, 504), (504, 642), (504, 396), (504, 396), (504, 366), (504, 504), (504, 504), (504, 504), (504, 258), (504, 396), (504, 396), (504, 366), (504, 504), (504, 258), (504, 258), (504, 258), (504, 258), (504, 258), (504, 258), (504, 258)]),
(key1,[(504, 726), (504, 726), (504, 726), (504, 726), (504, 678), (504, 504), (504, 726), (504, 726), (504, 726), (504, 678), (504, 504), (504, 504), (504, 504), (504, 726), (504, 552), (504, 552), (504, 678), (504, 504), (504, 504), (504, 504), (504, 504), (504, 504), (504, 330), (504, 552), (504, 552), (504, 282), (504, 504), (504, 504), (504, 504), (504, 330), (504, 330), (504, 330), (504, 282), (504, 504), (504, 330), (504, 330), (504, 330), (504, 282), (504, 108), (504, 330), (504, 108)])]
theorem walks : WalkTable big 3 finalKeys laws journeys=true := by decide +kernel
theorem walkable {T : Set Grid.Pt} {p : Grid.Pt} (hp : p ∈ T)
    (h : Constrained big finalKeys laws T p) : Grid.CanWalk T 3 p :=
  use_walk big_ball (by decide) walks hp h

end Broadcast.Four3
