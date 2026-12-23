import Broadcast.HermiteOpt
/-! Small kernel-reduced tests of both modes of the reference scan.
The codes retain orientation. They are not quotiented by reflection. -/
namespace Broadcast.Grid.Hermite
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

def atThree : Finset Code := {⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩}
def slopesFour : Finset Code := {⟨10,3,1⟩,⟨10,4,1⟩,⟨10,6,1⟩,⟨10,7,1⟩}

theorem three : winners false 3 3=atThree ∧ winners true 3 3=atThree := by
  decide +kernel

theorem four : winners false 4 4=insert ⟨5,2,2⟩ (insert ⟨5,3,2⟩ slopesFour) ∧
    winners true 4 4=slopesFour := by
  decide +kernel

end Broadcast.Grid.Hermite
