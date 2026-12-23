import Broadcast.Claims
import Mathlib.MeasureTheory.Integral.Prod

/-! Slice a solid vertically or horizontally. In one application the
lower surface is zero; in the other it cuts out the consecutive pair
claim. All horizontal and vertical slices use closed intervals. -/
open MeasureTheory Set
open scoped ENNReal Classical
noncomputable section
namespace Broadcast.Plane.Mass

def box (a b : ℝ) := Icc a b ×ˢ Icc a b
def region (t r : ℝ) (L : Pt → ℝ) : Set (Pt × ℝ) :=
  {v | v.2 ∈ Icc (0:ℝ) r ∧ boxDist v.1 0 ≤ t-v.2 ∧ L v.1 ≤ v.2}
def slice (t h : ℝ) (L : Pt → ℝ) : Set Pt :=
  {x | boxDist x 0 ≤ t-h ∧ L x ≤ h}
def depth (t r : ℝ) (L : Pt → ℝ) (x : Pt) :=
  max (min r (t-boxDist x 0) - max 0 (L x)) 0
def footprint (t : ℝ) (L : Pt → ℝ) (h : ℝ) := volume.real (slice t h L)

variable {t r h : ℝ} {L : Pt → ℝ}
theorem continuous_dist (p : Pt) : Continuous (fun x => boxDist x p) :=
  ((continuous_fst.sub continuous_const).abs).max ((continuous_snd.sub continuous_const).abs)

theorem mem_box {x : Pt} (a : ℝ) : x ∈ box (-a) a ↔ boxDist x 0 ≤ a := by
  simp only [box,mem_prod,mem_Icc,boxDist_le,Prod.fst_zero,Prod.snd_zero,sub_zero]

theorem box_volume (a b : ℝ) : volume.real (box a b) = (max (b-a) 0)^2 := by
  rw [measureReal_def,box,Measure.volume_eq_prod,Measure.prod_prod,ENNReal.toReal_mul,
    ← measureReal_def,Real.volume_real_Icc,pow_two]

theorem measurable_region (t r : ℝ) (hL : Continuous L) : MeasurableSet (region t r L) := by
  exact (measurableSet_Icc.preimage measurable_snd).inter
    ((measurableSet_le ((continuous_dist 0).comp continuous_fst).measurable
      (measurable_const.sub measurable_snd)).inter
        (measurableSet_le (hL.measurable.comp measurable_fst) measurable_snd))

theorem finite_region (t r : ℝ) (L : Pt → ℝ) :
    ((volume : Measure Pt).prod volume) (region t r L) ≠ ∞ := by
  have hs : region t r L ⊆ box (-t) t ×ˢ Icc (0:ℝ) r := by
    rintro ⟨x,h⟩ ⟨hh,hx,_⟩
    exact ⟨(mem_box t).mpr (hx.trans (sub_le_self _ hh.1)),hh⟩
  apply ne_of_lt
  apply lt_of_le_of_lt (measure_mono hs)
  rw [Measure.prod_prod,box,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
  finiteness

theorem column (t r : ℝ) (L : Pt → ℝ) (x : Pt) :
    (∫ h : ℝ, (region t r L).indicator (1 : Pt × ℝ → ℝ) (x,h)) = depth t r L x := by
  let s := Icc (max 0 (L x)) (min r (t-boxDist x 0))
  have hs : (fun h => (region t r L).indicator (1 : Pt × ℝ → ℝ) (x,h)) =
      s.indicator 1 := by
    ext h
    have he : (x,h) ∈ region t r L ↔ h ∈ s := by
      simp only [region,s,mem_ofPred_eq,mem_Icc,max_le_iff,le_min_iff]
      constructor <;> rintro ⟨_,_⟩ <;> (repeat' apply And.intro) <;> linarith
    simp [indicator,he]
  rw [hs,integral_indicator_one measurableSet_Icc,Real.volume_real_Icc]; rfl

theorem section_area (t r : ℝ) (hL : Continuous L) (h : ℝ) :
    (∫ x : Pt, (region t r L).indicator (1 : Pt × ℝ → ℝ) (x,h)) =
      (Icc 0 r).indicator (footprint t L) h := by
  by_cases hh : h ∈ Icc (0:ℝ) r
  · have he : (fun x => (region t r L).indicator (1 : Pt × ℝ → ℝ) (x,h)) =
        (slice t h L).indicator 1 := by ext; simp [indicator,region,slice,mem_Icc.mp hh]; split <;> rename_i he <;> simp [he]
    have hm : MeasurableSet (slice t h L) := (measurableSet_le (continuous_dist 0).measurable
      measurable_const).inter (measurableSet_le hL.measurable measurable_const)
    rw [he,integral_indicator_one hm,indicator_of_mem hh]; rfl
  · simp [indicator,region,hh,show ¬(0 ≤ h ∧ h ≤ r) from hh]

theorem slicing (t r : ℝ) (hL : Continuous L) :
    Integrable (depth t r L) ∧ IntegrableOn (footprint t L) (Icc 0 r) ∧
    (∫ x, depth t r L x) = ∫ h in Icc 0 r, footprint t L h := by
  let f := (region t r L).indicator (1 : Pt × ℝ → ℝ)
  have hf : Integrable f ((volume : Measure Pt).prod volume) :=
    (integrable_indicator_iff (measurable_region _ _ hL)).mpr
      (integrableOn_const (finite_region _ _ _))
  have hf₁ : (fun x => ∫ h, f (x,h)) = depth t r L := funext (column _ _ _)
  have hf₂ : (fun h => ∫ x, f (x,h)) = (Icc 0 r).indicator (footprint t L) :=
    funext (section_area _ _ hL)
  refine ⟨hf₁ ▸ hf.integral_prod_left, (integrable_indicator_iff measurableSet_Icc).mp
    (hf₂ ▸ hf.integral_prod_right),?_⟩
  rw [← integral_indicator measurableSet_Icc,← hf₁,← hf₂]
  exact integral_integral_swap (f:=fun x h => f (x,h)) hf

end Broadcast.Plane.Mass
end
