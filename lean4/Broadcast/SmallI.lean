import Broadcast.Scores
/-! Finite rounding arithmetic below t=64, without relying on
an externally supplied gcd table. -/
namespace Broadcast.Grid.Index

def round₂ (t r : ℕ) := if e t r=1 then d t r else Jₛ t r
def oddEight (t r : ℕ) := t=8 ∧ r=8
instance (t r) : Decidable (oddEight t r) := by unfold oddEight; infer_instance

def smallThree (t r : ℕ) :=
  t=r ∧ t ∈ ([12,20,28,32,36,42,52,56] : List ℕ)
instance (t r) : Decidable (smallThree t r) := by unfold smallThree; infer_instance

def finiteBound (t r : ℕ) :=
  let s := target t r
  s%2=0 ∧ (D t r)^2 ≤ s ∧ Close t r (s+2) ∧
    (t<22 → 3 ≤ r → cutoff t r ≤ s+2)

def finiteCover (t r : ℕ) := oddEight t r ∨
  (S₁ t r < S₂ t r → S₃ t r ≤ S₂ t r →
    Fits t r (round₂ t r) ∨ (t=9 ∧ r=9)) ∧
  (S₁ t r < S₃ t r → S₂ t r < S₃ t r → smallThree t r)

instance (t r) : Decidable (finiteBound t r) := by unfold finiteBound Close; infer_instance
instance (t r) : Decidable (finiteCover t r) := by unfold finiteCover; infer_instance

set_option maxHeartbeats 40000000 in
theorem finite_all : ∀ t r : Fin 64, 3 ≤ t.val → 2 ≤ r.val → r.val ≤ t.val →
    finiteBound t.val r.val ∧ finiteCover t.val r.val := by decide +kernel

theorem Range.finite {t r : ℕ} (h : Range t r) (ht : t < 64) :
    finiteBound t r ∧ finiteCover t r :=
  finite_all ⟨t,ht⟩ ⟨r,by have := h.ht; omega⟩ h.lower h.hr h.ht

end Broadcast.Grid.Index
