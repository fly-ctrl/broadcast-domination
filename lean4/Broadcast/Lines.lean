import Broadcast.Spectral

/-! A line is counted by the n distinct residues p+i d, 0 ≤ i < n.
For the four primitive directions this traverses exactly one line
on the n by n torus, independent of the choice of base point. -/
open Finset
noncomputable section
namespace Broadcast.Grid

def AxisPeriods (n : ℕ) (T : Set Pt) :=
  IsPeriod T ((n:ℤ),0) ∧ IsPeriod T (0,(n:ℤ))

def LineCounts (n : ℕ) (T : Set Pt) (d : Pt) := ∀ p q : Pt,
  ∑ i ∈ range n, bit T (p+i • d) = ∑ i ∈ range n, bit T (q+i • d)

def BalancedLines (n : ℕ) (T : Set Pt) :=
  LineCounts n T (1,0) ∧ LineCounts n T (0,1) ∧
  LineCounts n T (1,-1) ∧ LineCounts n T (1,1)

theorem AxisPeriods.all {n : ℕ} {T : Set Pt} (h : AxisPeriods n T) (v : Pt) :
    IsPeriod T (n • v) := by
  have he : n • v = v.1 • ((n:ℤ),(0:ℤ)) + v.2 • ((0:ℤ),(n:ℤ)) := by
    ext <;> simp [mul_comm]
  rw [he]
  exact (h.1.mult _).add (h.2.mult _)

end Broadcast.Grid

namespace Broadcast.Spectrum
open Grid

def picture (T : Set Pt) : Array2 := fun p => bit T p

variable {n t : ℕ} {T : Set Pt} {f : Array2}

theorem repeats_picture (h : AxisPeriods n T) : Repeats n (picture T) := by
  intro p q
  exact congrArg Nat.cast (bit_eq.mpr (h.all q p))

theorem picture_signal (t : ℕ) (T : Set Pt) (p : Pt) :
    signal t (picture T) p = (rawSignal t T p:ℂ) := by simp [signal,picture,rawSignal]

theorem same_picture : Same (signal t (picture T)) ↔ ConstantRaw t T := by
  constructor
  · intro h
    refine ⟨rawSignal t T 0,fun p => ?_⟩
    have he := h p 0
    rw [picture_signal,picture_signal] at he
    exact_mod_cast he
  · rintro ⟨r,hr⟩ p q
    rw [picture_signal,picture_signal,hr,hr]

theorem line_iff (n : ℕ) (T : Set Pt) (d : Pt) :
    LineCounts n T d ↔ Same (project n (picture T) d) := by
  unfold Same LineCounts project picture
  constructor <;> intro h p q <;> specialize h p q <;> exact_mod_cast h

theorem balanced_iff (hn : 0 < n) (h : AxisPeriods n T) :
    BalancedLines n T ↔ ∀ a b, Root n a → Root n b → Nontriv a b → Forbidden a b →
      coeff n a b (picture T) = 0 := by
  have hr := repeats_picture h
  have hh (d : Pt) : LineCounts n T d ↔
      ∀ a b, Root n a → Root n b → Nontriv a b → χ a b d = 1 → coeff n a b (picture T) = 0 := by
    rw [line_iff]
    have he := projection hn hr (-d)
    rw [neg_neg] at he
    rw [he]
    have eq (a b : ℂ) : χ a b (-d) = (χ a b d)⁻¹ := by simp [χ,zpow_neg,mul_comm]
    simp only [eq,inv_eq_one]
  rw [BalancedLines,hh,hh,hh,hh]
  constructor
  · rintro ⟨hx,hy,hu,hv⟩ a b ha hb ht (h₁|h₂|h₃|h₄)
    · exact hx _ _ ha hb ht (by simp [χ,h₁])
    · exact hy _ _ ha hb ht (by simp [χ,h₂])
    · exact hu _ _ ha hb ht (by simp [χ,h₃,hb.nz hn])
    · exact hv _ _ ha hb ht (by simpa [χ] using h₄)
  · intro he
    refine ⟨fun a b ha hb ht h' => he _ _ ha hb ht (.inl ?_),
      fun a b ha hb ht h' => he _ _ ha hb ht (.inr (.inl ?_)),
      fun a b ha hb ht h' => he _ _ ha hb ht (.inr (.inr (.inl ?_))),
      fun a b ha hb ht h' => he _ _ ha hb ht (.inr (.inr (.inr ?_)))⟩
    · simpa [χ] using h'
    · simpa [χ] using h'
    · simpa [χ,mul_inv_eq_one₀ (hb.nz hn)] using h'
    · simpa [χ] using h'

theorem axes_of_support (hn : 0 < n) (h : AxisPeriods n T) (m : ℕ)
    (hs : ∀ a b, Root n a → Root n b → Nontriv a b → coeff n a b (picture T) ≠ 0 →
      Root m a ∧ Root m b) : AxisPeriods m T := by
  have he (a b : ℂ) (ha : Root n a) (hb : Root n b) (hc : coeff n a b (picture T) ≠ 0) :
      Root m a ∧ Root m b := by
    by_cases hh : Nontriv a b
    · exact hs a b ha hb hh hc
    unfold Nontriv at hh
    push Not at hh
    simp [Root,hh]
  have hx (d : Pt) (hh : ∀ a b, Root m a → Root m b → χ a b (-d) = 1) : IsPeriod T d := by
    intro p
    have hu := freq_invariant hn (repeats_picture h) d
      (fun a b ha hb hc => hh _ _ (he a b ha hb hc).1 (he a b ha hb hc).2) p
    unfold picture at hu
    exact bit_eq.mp (by exact_mod_cast hu)
  constructor
  · apply hx
    intro a b ha hb
    simp [χ,zpow_neg,show a^m = 1 from ha]
  · apply hx
    intro a b ha hb
    simp [χ,zpow_neg,show b^m = 1 from hb]

theorem support (hn : 0 < n) (h : AxisPeriods n T) (hc : ConstantRaw t T)
    {a b : ℂ} (ha : Root n a) (hb : Root n b) (ht : Nontriv a b)
    (he : coeff n a b (picture T) ≠ 0) : transform t a b = 0 := by
  have hr := repeats_picture h
  have hz := (same_iff hn (hr.signal t)).mp (same_picture.mpr hc) a b ha hb ht
  rw [coeff_signal hn hr ha hb] at hz
  exact (mul_eq_zero.mp hz).resolve_right he

theorem sufficient (ht : 0 < t) (hz : ∀ a b, Root (2*t) a → Root (2*t) b →
    ¬ Forbidden a b → transform t a b = 0)
    (hp : AxisPeriods (2*t) T) (hl : BalancedLines (2*t) T) : ConstantRaw t T := by
  have hn : 0 < 2*t := by omega
  have hr := repeats_picture hp
  apply same_picture.mp
  apply (same_iff hn (hr.signal t)).mpr
  intro a b ha hb he
  rw [coeff_signal hn hr ha hb]
  by_cases hf : Forbidden a b
  · rw [(balanced_iff hn hp).mp hl a b ha hb he hf,mul_zero]
  · rw [hz a b ha hb hf,zero_mul]

end Broadcast.Spectrum
end
