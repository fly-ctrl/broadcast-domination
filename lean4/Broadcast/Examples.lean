import Broadcast.Cyclic

/-! Kernel calculations on receiver phases, followed by theorems on all of ℤ². -/
namespace Broadcast.Grid

def near : Finset Pt := {(0,0), (1,0), (-1,0), (0,1), (0,-1)}
def near2 : Finset Pt := {(0,0), (1,0), (-1,0), (0,1), (0,-1),
  (1,1), (1,-1), (-1,1), (-1,-1), (2,0), (-2,0), (0,2), (0,-2)}

theorem mod17 :
    Covers 3 3 (cyclic 17 4 {0,3,10}) ∧ density (cyclic 17 4 {0,3,10}) = 3/17 := by
  constructor
  · apply cyclic_covers (by decide) _ _ _ _ near2
    decide +kernel
  · rw [cyclic_density (by decide) _ (by decide +kernel),
      show ({0,3,10} : Finset ℤ).card = 3 by decide +kernel]
    norm_num

theorem mod9 :
    Covers 3 4 (cyclic 9 2 {0,4}) ∧ density (cyclic 9 2 {0,4}) = 2/9 := by
  constructor
  · apply cyclic_covers (by decide) _ _ _ _ near2
    decide +kernel
  · rw [cyclic_density (by decide) _ (by decide +kernel),
      show ({0,4} : Finset ℤ).card = 2 by decide +kernel]
    norm_num

theorem mod4 :
    Covers 2 3 (cyclic 4 2 {0,1}) ∧ density (cyclic 4 2 {0,1}) = 1/2 := by
  constructor
  · apply cyclic_covers (by decide) _ _ _ _ near
    decide +kernel
  · rw [cyclic_density (by decide) _ (by decide +kernel),
      show ({0,1} : Finset ℤ).card = 2 by decide +kernel]
    norm_num

theorem mod3 :
    Covers 2 4 (cyclic 3 1 {1,2}) ∧ density (cyclic 3 1 {1,2}) = 2/3 := by
  constructor
  · apply cyclic_covers (by decide) _ _ _ _ near
    decide +kernel
  · rw [cyclic_density (by decide) _ (by decide +kernel),
      show ({1,2} : Finset ℤ).card = 2 by decide +kernel]
    norm_num

theorem mod5 :
    Covers 2 1 (cyclic 5 2 {0}) ∧ density (cyclic 5 2 {0}) = 1/5 := by
  constructor
  · apply cyclic_covers (by decide) _ _ _ _ near
    decide +kernel
  · rw [cyclic_density (by decide) _ (by decide +kernel)]
    norm_num

theorem upper33 : delta 3 3 ≤ 3/17 := (delta_le mod17.1).trans_eq mod17.2
theorem upper34 : delta 3 4 ≤ 2/9 := (delta_le mod9.1).trans_eq mod9.2

theorem strength_one {r : ℕ} (hr : 1 < r) (T : Set Pt) : ¬ Covers 1 r T := by
  intro h
  obtain ⟨s,_,hs⟩ := h 0
  have : ∑ q ∈ s, power 1 0 q ≤ ∑ q ∈ ({0} : Finset Pt), power 1 0 q := by
    apply total_le
    rintro ⟨x,y⟩ _ hp
    simp [power,dist] at hp
    simp [Prod.ext_iff]
    omega
  have h' := hs.trans this
  simp [power, dist] at h'
  omega

end Broadcast.Grid
