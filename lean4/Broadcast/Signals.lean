import Broadcast.Receipts
import Broadcast.Standard
import Broadcast.Scaling
/-! Match the original "sum over all towers" convention literally.
These support proofs give summability before using infinite sums. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid

theorem all_towers (T : Set Pt) (t : ℕ) (p : Pt) :
    Summable (T.indicator (power t p)) ∧
    (∑' q, T.indicator (power t p) q) = rawSignal t T p := by
  have hz : ∀ q∉nearby t T p, T.indicator (power t p) q=0 := by
    intro q hq
    by_cases h : q∈T
    · rw [Set.indicator_of_mem h]
      simp only [in_nearby,h,and_true] at hq
      unfold power dist
      unfold dist at hq
      omega
    exact Set.indicator_of_notMem h _
  refine ⟨summable_of_ne_finset_zero hz,?_⟩
  rw [tsum_eq_sum hz,← receipt_raw,receipt_sum]
  exact sum_congr rfl fun q hq => by
    rw [Set.indicator_of_mem (in_nearby.mp hq).2]
    simp [capped,power]

theorem covers_iff_tsum (t r : ℕ) (T : Set Pt) :
    Covers t r T ↔ ∀ p, r ≤ ∑' q, T.indicator (power t p) q := by
  simp only [raw_iff,(all_towers _ _ _).2]

theorem feasible_iff {t r : ℕ} : (∃ T, Covers t r T) ↔ r ≤ mass t t := by
  refine ⟨?_,fun h => ⟨_,covers_univ_mass h⟩⟩
  rintro ⟨T,h⟩
  have hu : Covers t r Set.univ := by
    intro p
    obtain ⟨s,_,hs⟩ := h p
    exact ⟨s,fun _ _ => Set.mem_univ _,hs⟩
  exact ((receipt_iff (.inr le_rfl)).mp hu 0).trans_eq (tower_receipt le_rfl _)

theorem standard_full : Standard Set.univ := by
  refine ⟨1,0,by decide,?_⟩
  ext p; simp [congruence]

theorem hierarchy {t r : ℕ} (hr : r ≤ mass t t) :
    delta t r ≤ deltaLat t r ∧ deltaLat t r ≤ deltaStandard t r := by
  have hv := covers_univ_mass hr
  constructor
  · refine le_csInf ⟨_,_,standard_full.single,hv,rfl⟩ ?_
    rintro _ ⟨T,_,hc,rfl⟩
    exact delta_le hc
  · refine le_csInf ⟨_,_,standard_full,hv,rfl⟩ ?_
    rintro _ ⟨T,hs,hc,rfl⟩
    exact Index.grid_lat_le hs.single hc

end Broadcast.Grid

namespace Broadcast.Plane
variable {t r n : ℝ} {T : Set Pt} {p : Pt}

theorem window_total (hl : Local T) (ht : 0 ≤ t) (hn : 0 ≤ n) (hp : p∈square n) :
    Summable (T.indicator (power t p)) ∧
    (∑' q, T.indicator (power t p) q) =
      ∑ q ∈ (hl (n+t) (add_nonneg hn ht)).toFinset, power t p q := by
  let hf := hl (n+t) (add_nonneg hn ht)
  have hz : ∀ q∉hf.toFinset, T.indicator (power t p) q=0 := by
    intro q hq
    by_cases h : q∈T
    · rw [Set.indicator_of_mem h,power]
      apply max_eq_right
      by_contra! he
      unfold dist at he
      exact hq (hf.mem_toFinset.mpr ⟨h,near_square hp
        (by linarith [abs_nonneg (p.2-q.2)]) (by linarith [abs_nonneg (p.1-q.1)])⟩)
    exact Set.indicator_of_notMem h _
  refine ⟨summable_of_ne_finset_zero hz,?_⟩
  rw [tsum_eq_sum hz]
  exact sum_congr rfl fun _ hq => Set.indicator_of_mem (hf.mem_toFinset.mp hq).1 _

theorem covers_iff_tsum (hl : Local T) (ht : 0 ≤ t) :
    Covers t r T ↔ ∀ p, r ≤ ∑' q, T.indicator (power t p) q := by
  rw [covers_iff_windows ht hl]
  constructor
  · intro hw p
    let n := |p.1|+|p.2|+1
    have hn : 0≤n := by unfold n;positivity
    have hp : p∈square n := by
      rw [square_mem];dsimp [n]
      constructor <;> constructor <;> linarith [neg_le_abs p.1,neg_le_abs p.2,le_abs_self p.1,
        le_abs_self p.2,abs_nonneg p.1,abs_nonneg p.2]
    exact (hw n hn p hp).trans_eq (window_total hl ht hn hp).2.symm
  exact fun h _ hn _ hp => (h _).trans_eq (window_total hl ht hn hp).2

end Broadcast.Plane
end
