import Broadcast.Distinct
/-! Theorem D, including the quantifier over arbitrary sets. -/
open Finset
noncomputable section
namespace Broadcast.Spectrum
open Grid
variable {n t : ℕ} {a b : ℂ} {T : Set Pt}

theorem zero_set (ht : 3 ≤ t) (hn : 0 < n) (ha : Root n a) (hb : Root n b)
    (h : Nontriv a b) :
    transform t a b = 0 ↔ ¬Forbidden a b ∧ Root (2*t) a ∧ Root (2*t) b := by
  refine ⟨fun he => ?_,fun ⟨hf,h₁,h₂⟩ => regular_zero (by omega) h₁ h₂ hf⟩
  have hf := no_forbidden ht hn ha hb h he
  refine ⟨hf,?_⟩
  unfold Forbidden at hf
  push Not at hf
  refine separate (by omega) hn ha hb (equal_P t (ha.nz hn) (hb.nz hn) he) hf.1 hf.2.1 ?_
  rintro (e|e)
  · exact hf.2.2.1 e
  · exact hf.2.2.2 (by rw [e,inv_mul_cancel₀ (hb.nz hn)])

theorem forced (ht : 3 ≤ t) (h : ConstantRaw t T) : AxisPeriods (2*t) T := by
  obtain ⟨n,hn,hp⟩ := first_period (by omega) h
  have hu : AxisPeriods n T := ⟨by simpa using hp (1,0),by simpa using hp (0,1)⟩
  apply axes_of_support hn hu
  intro a b ha hb he hc
  exact ((zero_set ht hn ha hb he).mp (support hn hu h ha hb he hc)).2

end Broadcast.Spectrum
namespace Broadcast.Grid

variable {n t : ℕ} {T : Set Pt}
theorem exact_D (ht : 3 ≤ t) (T : Set Pt) :
    ConstantRaw t T ↔ AxisPeriods (2*t) T ∧ BalancedLines (2*t) T := by
  constructor
  · intro h
    have hp := Spectrum.forced ht h
    exact ⟨hp,balanced_any ht h (by omega) hp⟩
  · exact fun ⟨hp,hl⟩ => D_sufficient (by omega) hp hl

theorem LineCounts.same {u v : Pt} (hn : 0 < n) (hu : LineCounts n T u)
    (hv : LineCounts n T v) (p q : Pt) : ∑ i ∈ range n, bit T (p+i • u) =
    ∑ j ∈ range n, bit T (q+j • v) := by
  apply Nat.eq_of_mul_eq_mul_left hn
  calc
    _ = ∑ j ∈ range n, ∑ i ∈ range n, bit T (j • v+i • u) := by
      rw [sum_congr rfl (fun j _ => hu (j • v) p)]; simp
    _ = ∑ i ∈ range n, ∑ j ∈ range n, bit T (i • u+j • v) := by
      rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [add_comm]
    _ = _ := by rw [sum_congr rfl (fun i _ => hv (i • u) q)]; simp

def FourLines (n : ℕ) (T : Set Pt) := ∃ k, ∀ u : Pt,
  u ∈ ({(1,0),(0,1),(1,-1),(1,1)} : Finset Pt) → ∀ p : Pt, ∑ i ∈ range n, bit T (p+i • u) = k

theorem four_iff (hn : 0 < n) : BalancedLines n T ↔ FourLines n T := by
  constructor
  · rintro ⟨hu,hv,hx,hy⟩
    refine ⟨∑ i ∈ range n, bit T ((0:Pt)+i • ((1,0):Pt)),fun u h p => ?_⟩
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact hu p _
    · exact hv.same hn hu p _
    · exact hx.same hn hu p _
    · exact hy.same hn hu p _
  · rintro ⟨k,h⟩
    have e (u) (hu : u ∈ ({(1,0),(0,1),(1,-1),(1,1)} : Finset Pt)) :
        LineCounts n T u := fun p q => (h u hu p).trans (h u hu q).symm
    exact ⟨e _ (by decide),e _ (by decide),e _ (by decide),e _ (by decide)⟩

theorem exact_D_common (ht : 3 ≤ t) (T : Set Pt) :
    ConstantRaw t T ↔ AxisPeriods (2*t) T ∧ FourLines (2*t) T := by
  rw [exact_D ht,four_iff (by omega)]

end Broadcast.Grid
end
