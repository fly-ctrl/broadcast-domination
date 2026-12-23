import Broadcast.Slope

/-! The count at the end of §31 concerns the exact optimum over all
standard patterns. It can be checked without enumerating slopes again. -/
open Finset
namespace Broadcast.Grid.Index
def beyondFirst : Finset (ℕ × ℕ) :=
  (Icc 3 63 ×ˢ Icc 3 63).filter fun x =>
    x.2 ≤ x.1 ∧ S₁ x.1 x.2 < target x.1 x.2

theorem mem_beyondFirst {t r : ℕ} :
    (t,r) ∈ beyondFirst ↔ 3 ≤ r ∧ r ≤ t ∧ t ≤ 63 ∧
      ∃ (d : ℕ) (b : ℤ), 0 < d ∧ Covers t r (cyclic d b {0}) ∧ S₁ t r < 2*(d:ℤ) := by
  simp only [beyondFirst,mem_filter,mem_product,mem_Icc]
  constructor
  · rintro ⟨⟨⟨ht,hu⟩,hr,_⟩,hrt,hs⟩
    have h : Range t r := ⟨ht,by omega,hrt⟩
    obtain ⟨hl,he,_⟩ := modulus_spec h
    exact ⟨hr,hrt,hu,_,_,hl,(slope_spec h).2,he ▸ hs⟩
  · rintro ⟨hr,hrt,hu,d,b,hd,hc,hs⟩
    have h : Range t r := ⟨by omega,by omega,hrt⟩
    have hb : d ≤ modulus t r := (optimalPattern_correct h).2.2.2.2 d b hd hc
    have he := (modulus_spec h).2.1
    exact ⟨⟨⟨hr.trans hrt,hu⟩,hr,hrt.trans hu⟩,hrt,by omega⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem sixty_nine : beyondFirst.card = 69 := by
  decide +kernel

theorem exception_eight (t r : ℕ) :
    target t r ≠ max (S₁ t r) (max (S₂ t r) (S₃ t r)) ↔ t = 8 ∧ r = 8 := by
  by_cases h : t=8 ∧ r=8
  · rcases h with ⟨rfl,rfl⟩
    decide +kernel
  simp [target,h]

end Broadcast.Grid.Index
