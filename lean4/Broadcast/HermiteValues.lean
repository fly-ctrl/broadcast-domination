import Broadcast.HermiteCases
/-! Extract two unrestricted-in-parameter-space comparisons for the
lattice and standard classes using only the quotient tests for those
inputs. Neither general formula G nor I is used by these proofs. -/
namespace Broadcast.Grid.Hermite
variable {t r : ℕ} {h : Code}

theorem minimum_lattice (hr : 0<r) (ht : r≤t) (hs : h∈winners false t r) :
    deltaLat t r=1/((h.a:ℝ)*h.g) := by
  obtain ⟨hh,ha,hc,hx⟩ := (winning hr ht).mp hs
  rw [←fraction hh,deltaLat]
  apply IsLeast.csInf_eq
  refine ⟨⟨_,ha.1,hc,rfl⟩,?_⟩
  rintro _ ⟨T,hT,hu,rfl⟩
  exact hx T ⟨hT,by simp⟩ hu

theorem minimum_standard (hr : 0<r) (ht : r≤t) (hs : h∈winners true t r) :
    deltaStandard t r=1/((h.a:ℝ)*h.g) := by
  obtain ⟨hh,ha,hc,hx⟩ := (winning hr ht).mp hs
  rw [←fraction hh,deltaStandard]
  apply IsLeast.csInf_eq
  refine ⟨⟨_,ha.2 rfl,hc,rfl⟩,?_⟩
  rintro _ ⟨T,hT,hu,rfl⟩
  exact hx T ⟨hT.single,fun _ => hT⟩ hu

theorem confirm :
    deltaLat 3 3=1/5 ∧ deltaStandard 3 3=1/5 ∧
    deltaLat 4 4=1/10 ∧ deltaStandard 4 4=1/10 := by
  have a : (⟨5,1,1⟩:Code)∈atThree := by decide
  have b : (⟨5,2,2⟩:Code)∈insert ⟨5,2,2⟩ (insert ⟨5,3,2⟩ slopesFour) := by decide
  have c : (⟨10,3,1⟩:Code)∈slopesFour := by decide
  rw [minimum_lattice (h:=⟨5,1,1⟩) (by decide) le_rfl (by rw [three.1];exact a),
      minimum_standard (h:=⟨5,1,1⟩) (by decide) le_rfl (by rw [three.2];exact a),
      minimum_lattice (h:=⟨5,2,2⟩) (by decide) le_rfl (by rw [four.1];exact b),
      minimum_standard (h:=⟨10,3,1⟩) (by decide) le_rfl (by rw [four.2];exact c)]
  norm_num

end Broadcast.Grid.Hermite
