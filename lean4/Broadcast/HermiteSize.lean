import Broadcast.HermiteEight
import Broadcast.HermiteNine
/-! Count the filtered band itself. In particular there are no
repetitions in the list of screened Hermite codes. -/
namespace Broadcast.Grid.Hermite

theorem band_nodup (n : ℕ) : (band n).Nodup := by
  rw [band,List.nodup_flatMap]
  constructor
  · intro i _
    dsimp only
    rw [List.nodup_flatMap]
    constructor
    · intro j _
      exact List.nodup_range.map (by
        intro b b' he
        simp only [Code.mk.injEq] at he
        omega)
    apply List.Pairwise.imp _ List.nodup_range
    intro j k h x hx hy
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨c,_,hc⟩ := List.mem_map.mp hy
    simp only [Code.mk.injEq] at hc
    omega
  apply List.Pairwise.imp _ List.nodup_range
  intro i j he x hx hy
  simp only [List.mem_flatMap,List.mem_map] at hx hy
  obtain ⟨u,_,b,_,rfl⟩ := hx
  obtain ⟨v,_,c,_,hc⟩ := hy
  simp only [Code.mk.injEq] at hc
  omega

def screened (a b : ℤ) (t r : ℕ) :=
  (band (mass t r/r)).filter fun h => decide (a < index h ∨ (h.g=1 ∧ b < index h))

theorem distinct (a b : ℤ) (t r : ℕ) : (screened a b t r).Nodup :=
  (band_nodup _).filter _

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
theorem lengths :
    (screened 40 39 8 8).length=222 ∧ badEight.length=222 ∧
    (screened 49 49 9 9).length=437 ∧ badNine.length=437 ∧
    atThree.card=4 ∧ slopesFour.card=4 ∧
    (insert ⟨5,2,2⟩ (insert ⟨5,3,2⟩ slopesFour)).card=6 := by decide +kernel

end Broadcast.Grid.Hermite
