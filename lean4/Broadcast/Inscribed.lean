import Broadcast.LevelArea
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Broadcast.Plane.Mass

variable {r t a h x : ℝ} {A : Pt}

def start (t r h a : ℝ) := max (h-t) (a+r-t-h)

theorem line_inside (ht : r ≤ t) (ha : 0 ≤ a) (ha' : a ≤ 2*t-r-r/3)
    (hx : x ∈ Icc (start t r h a) (start t r h a+side r h)) :
    |x| ≤ t-h ∧ |x-a| ≤ t-r+h := by
  rw [mem_Icc,start,max_le_iff,← max_add_add_right,le_max_iff] at hx
  have h₁ : side r h ≤ r/3 := min_le_left ..
  have h₂ : side r h ≤ 2*h := min_le_of_right_le (min_le_left ..)
  have h₃ : side r h ≤ 2*(r-h) := min_le_of_right_le (min_le_right ..)
  rw [abs_le,abs_le]
  rcases hx with ⟨_,h|h⟩ <;> constructor <;> constructor <;> linarith

def band (t r h a : ℝ) := Icc (start t r h a) (start t r h a + side r h)

theorem inscribed (ht : r ≤ t) (ha : 0 ≤ A.1) (hb : 0 ≤ A.2)
    (hu : A.1 ≤ 2*t-r-r/3) (hv : A.2 ≤ 2*t-r-r/3) (hh : h ∈ Icc 0 r) :
    side r h ^ 2 ≤ footprint t (bottom t r A) h := by
  have hs : band t r h A.1 ×ˢ band t r h A.2 ⊆ slice t h (bottom t r A) := by
    rintro x ⟨hx,hy⟩
    have h₁ := line_inside ht ha hu hx
    have h₂ := line_inside ht hb hv hy
    refine ⟨by simpa [boxDist] using max_le h₁.1 h₂.1,?_⟩
    unfold bottom boxDist
    linarith [max_le h₁.2 h₂.2]
  have hl : 0 ≤ side r h := by
    rw [side]; exact le_min (by linarith [hh.1,hh.2]) (le_min (by linarith [hh.1]) (by linarith [hh.2]))
  have hf : volume (slice t h (bottom t r A)) ≠ ∞ := by
    have hu' : slice t h (bottom t r A) ⊆ box (-(t-h)) (t-h) :=
      fun _ hx => (mem_box _).mpr hx.1
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono hu')
    rw [box,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc]
    finiteness
  unfold footprint
  apply le_trans _ (measureReal_mono hs hf)
  rw [Measure.volume_eq_prod,measureReal_prod_prod,band,band,Real.volume_real_Icc,Real.volume_real_Icc,
    add_sub_cancel_left,add_sub_cancel_left,max_eq_left hl,pow_two]

theorem overlap_integrable (t : ℝ) (hr : 0 ≤ r) (A : Pt) : Integrable (overlap t r A) := by
  rw [overlap_depth t hr]
  exact (slicing t r (continuous_const.add (continuous_dist A))).1

theorem cost (hr : 0 ≤ r) (ht : r ≤ t) (ha : 0 ≤ A.1) (hb : 0 ≤ A.2)
    (hu : A.1 ≤ 2*t-r-r/3) (hv : A.2 ≤ 2*t-r-r/3) :
    7*r^3/81 ≤ ∫ x, overlap t r A x := by
  have hc : Continuous (bottom t r A) := continuous_const.add (continuous_dist A)
  have he := slicing t r hc
  rw [overlap_depth t hr,he.2.2,← side_integral hr]
  exact setIntegral_mono_on ((side_cont r).pow 2).integrableOn_Icc he.2.1 measurableSet_Icc
    (fun _ => inscribed ht ha hb hu hv)

end Broadcast.Plane.Mass
end
