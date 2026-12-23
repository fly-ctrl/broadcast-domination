import Broadcast.Sieve
/-! Short-vector remainder of the finite arithmetic. -/
namespace Broadcast.Grid.Index

set_option maxHeartbeats 40000000
set_option maxRecDepth 8000

theorem short_3 : ∀ t r : Fin 22, 3 ≤ t.val → t.val ≤ 14 →
    3 ≤ r.val → r.val ≤ t.val → sweep t.val r.val = true := by decide +kernel

theorem short_15 : ∀ t r : Fin 22, 15 ≤ t.val → t.val ≤ 17 →
    3 ≤ r.val → r.val ≤ t.val → sweep t.val r.val = true := by decide +kernel

theorem short_18 : ∀ t r : Fin 22, 18 ≤ t.val → t.val ≤ 19 →
    3 ≤ r.val → r.val ≤ t.val → sweep t.val r.val = true := by decide +kernel

theorem short_20 : ∀ t r : Fin 22, 20 ≤ t.val → t.val ≤ 20 →
    3 ≤ r.val → r.val ≤ t.val → sweep t.val r.val = true := by decide +kernel

theorem short_21 : ∀ t r : Fin 22, 21 ≤ t.val → t.val ≤ 21 →
    3 ≤ r.val → r.val ≤ t.val → sweep t.val r.val = true := by decide +kernel

theorem Case.small {t r : ℕ} {p q z w : ℤ} (h : Case t r p q z w)
    (hr : 3 ≤ r) (ht : t < 22) (hp : p ≤ t) (ha : cutoff t r ≤ H p q z w) :
    H p q z w = best t r ∧ (Families t r p q z w ∨ Extra t r p q z w) := by
  have hh := h.ht
  have hs : sweep t r = true := by
    let T : Fin 22 := ⟨t,ht⟩
    let R : Fin 22 := ⟨r,by omega⟩
    rcases le_or_gt t 14 with h₀|h₀
    · exact short_3 T R h.lower h₀ hr hh
    rcases le_or_gt t 17 with h₁|h₁
    · exact short_15 T R (by change 15 ≤ t; omega) h₁ hr hh
    rcases le_or_gt t 19 with h₂|h₂
    · exact short_18 T R (by change 18 ≤ t; omega) h₂ hr hh
    rcases le_or_gt t 20 with h₃|h₃
    · exact short_20 T R (by change 20 ≤ t; omega) h₃ hr hh
    exact short_21 T R (by change 21 ≤ t; omega) (by change t ≤ 21; omega) hr hh
  obtain ⟨he,hb⟩ := h.of_sweep hp ha hs
  refine ⟨he,?_⟩
  rcases hb with h₀|h₀|h₀
  · exact .inl (.inl h₀)
  · exact .inl (.inr ⟨_,h₀⟩)
  · exact .inr h₀

end Broadcast.Grid.Index
