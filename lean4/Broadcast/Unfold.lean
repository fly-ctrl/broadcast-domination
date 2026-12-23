import Broadcast.Inscribed
/-! Unfold a periodic sum by the half-open real parallelogram. A fixed
finite set of translations suffices throughout the proof. -/
open MeasureTheory Set Finset
open scoped ENNReal Classical
noncomputable section
namespace Broadcast.Plane.Mass
variable {A B p x : Pt} {t r : ℝ}

def nearby (t : ℝ) (A B p : Pt) :=
  |p.1| ≤ t+margin A B ∧ |p.2| ≤ t+margin A B

theorem finite_near (hd : det A B ≠ 0) (ht : 0 ≤ t) :
    {p ∈ lattice A B | nearby t A B p}.Finite := by
  have hn := margin_nn A B
  apply (lattice_local hd (t+margin A B+1) (by linarith)).subset
  rintro p ⟨hp,h⟩
  rw [nearby,abs_le,abs_le] at h
  refine ⟨hp,square_mem.mpr ?_⟩
  constructor <;> constructor <;> linarith

theorem near_of_ball (hx : x ∈ tile A B 0) (hd : boxDist (p+x) 0 ≤ t) :
    nearby t A B p := by
  have hb := tile_bound hx
  rw [boxDist_le] at hd
  simp only [Prod.fst_zero,Prod.snd_zero,Prod.fst_add,Prod.snd_add,sub_zero,abs_le] at hb hd
  rw [nearby,abs_le,abs_le]
  constructor <;> constructor <;> linarith

theorem tile_eq (A B p : Pt) : tile A B p = (p + ·) '' tile A B 0 := by
  simp [tile]

theorem sum_int {s : Finset Pt} {g : Pt → ℝ} (hd : det A B ≠ 0)
    (hg : Integrable g) (hs : ∀ p, p ∈ s ↔ p ∈ lattice A B ∧ nearby t A B p)
    (hv : ∀ x, t < boxDist x 0 → g x = 0) :
    IntegrableOn (fun x => ∑ p ∈ s, g (p+x)) (tile A B 0) ∧
    (∫ x in tile A B 0, ∑ p ∈ s, g (p+x)) = ∫ x, g x := by
  let _ := volume_haar
  have hsub : (s : Set Pt) ⊆ lattice A B := fun p hp => ((hs _).mp hp).1
  have hi (p : Pt) (_ : p ∈ s) : IntegrableOn (fun x => g (p+x)) (tile A B 0) :=
    ((measurePreserving_add_left volume p).integrable_comp hg.aestronglyMeasurable |>.mpr hg).integrableOn
  refine ⟨integrable_finsetSum s hi,?_⟩
  have he : (∫ x in ⋃ p ∈ s, tile A B p, g x) = ∫ x, g x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    apply hv
    by_contra! hn
    obtain ⟨p,hp,u,hu,rfl⟩ := decomposition hd y
    have hx : mat A B u ∈ tile A B 0 := ⟨_,⟨u,hu,rfl⟩,zero_add _⟩
    exact hy (Set.mem_iUnion₂.mpr ⟨p,(hs p).mpr ⟨hp,near_of_ball hx hn⟩,_,⟨u,hu,rfl⟩,rfl⟩)
  rw [integral_finsetSum s hi,← he,integral_biUnion_finset s (fun p _ => tile_measurable hd p)
    ((tile_disjoint hd).subset hsub) (fun _ _ => hg.integrableOn)]
  apply sum_congr rfl
  intro p _
  rw [tile_eq A B p]
  have hm : MeasurableEmbedding (p+·) :=
    (continuous_const.add continuous_id).measurableEmbedding (fun _ _ h => add_left_cancel h)
  exact ((measurePreserving_add_left volume p).setIntegral_image_emb hm g (tile A B 0)).symm

theorem cap_nonneg (t : ℝ) (hr : 0 ≤ r) (x : Pt) : 0 ≤ cap t r x :=
  le_min hr (le_max_right ..)

theorem cap_vanish (hr : 0 ≤ r) (x : Pt) (hx : t ≤ boxDist x 0) : cap t r x = 0 := by
  rw [cap,max_eq_right (sub_nonpos.mpr hx),min_eq_right hr]

theorem overlap_vanish (hr : 0 ≤ r) (A x : Pt) (hx : t ≤ boxDist x 0) : overlap t r A x = 0 := by
  rw [overlap,claim,cap_vanish hr x hx,zero_add,cap,max_eq_right (sub_nonpos.mpr (min_le_left ..))]

theorem cap_sum {s : Finset Pt} (hr : 0 ≤ r) (hx : x ∈ tile A B 0)
    (hs : ∀ p, p ∈ s ↔ p ∈ lattice A B ∧ nearby t A B p)
    (hc : Served t r (lattice A B) x) : r ≤ ∑ p ∈ s, cap t r (p+x) := by
  obtain ⟨u,hu,h⟩ := hc
  have h' := capped_real hr (fun p => le_max_right (t-boxDist x p) 0) h
  let U := u.filter fun p => boxDist x p ≤ t
  have he : (∑ p ∈ u, min r (max (t-boxDist x p) 0)) = ∑ p ∈ U, cap t r (-p+x) := by
    have hm (p : Pt) : boxDist (-p+x) 0 = boxDist x p := by simp [boxDist,sub_eq_neg_add]
    simp only [cap,hm,U,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split
    · rfl
    next hh => rw [max_eq_right (by linarith : t-boxDist x p ≤ 0),min_eq_right hr]
  refine (h'.trans_eq he).trans ?_
  have hsub : (U.image Neg.neg) ⊆ s := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hq,hd⟩ := mem_filter.mp hq
    exact (hs _).mpr ⟨lattice_neg (hu q hq),near_of_ball hx (by simpa [boxDist,sub_eq_neg_add] using hd)⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => cap_nonneg t hr (p+x)))
  rw [sum_image neg_injective.injOn]

end Broadcast.Plane.Mass
end
