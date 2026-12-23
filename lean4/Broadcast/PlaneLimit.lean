import Broadcast.Tiling

/-! §4. The small-demand limit and the plane counterexample.
An open ball of positive reception fits inside a half-open diamond. -/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Broadcast.Plane

def diamond (p : Pt) (t : ℝ) := (p + ·) '' (xy '' square t)

theorem diamond_area (p : Pt) {t : ℝ} (ht : 0 ≤ t) :
    volume (diamond p t) = ENNReal.ofReal (2*t^2) := by
  let _ := volume_haar
  rw [diamond, Set.image_add_left, measure_preimage_add, xy,
    Measure.addHaar_image_linearMap, mat_det, square_area ht, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  norm_num [det]
  ring

theorem diamond_mem {x p : Pt} {t : ℝ} (h : dist x p < t) : x ∈ diamond p t := by
  refine ⟨_,⟨uv (x-p),?_,rfl⟩,by simp⟩
  rw [← dist_uv, boxDist,max_lt_iff,abs_lt,abs_lt] at h
  rw [square_mem,map_sub,Prod.fst_sub,Prod.snd_sub]
  exact ⟨⟨h.1.1.le,h.1.2⟩,⟨h.2.1.le,h.2.2⟩⟩

theorem window_lower {t r n : ℝ} (ht : 0 < t) (hr : 0 < r) (hn : 0 ≤ n)
    {T : Set Pt} (hl : Local T) (hc : Covers t r T) :
    4*n^2 ≤ (count T (n+t) : ℝ) * (2*t^2) := by
  have hf := hl (n+t) (add_nonneg hn ht.le)
  have hs : square n ⊆ ⋃ q ∈ hf.toFinset, diamond q t := by
    intro p hp
    have hw := covers_iff_windows ht.le hl |>.mp hc n hn p hp
    obtain ⟨q,hq,hq'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hr.trans_le hw).ne'
    refine Set.mem_iUnion₂.mpr ⟨q,hq,diamond_mem ?_⟩
    by_contra! he
    exact hq' (max_eq_right (sub_nonpos.mpr he))
  have h := (measure_mono (μ := volume) hs).trans
    (measure_biUnion_finset_le hf.toFinset (fun q => diamond q t))
  rw [count,Set.ncard_eq_toFinset_card _ hf, ← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  simpa [square_area hn,diamond_area _ ht.le,ENNReal.ofReal_mul] using h

theorem area_lower {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    ENNReal.ofReal (1/(2*t^2)) ≤ delta t r := by
  apply le_delta
  intro T hl hc
  have hz : Tendsto (fun n : ℝ => t/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun n : ℝ => (1-t/n)^2/(2*t^2)) atTop (𝓝 (1/(2*t^2))) := by
    simpa only [sub_zero, one_pow] using (((tendsto_const_nhds (x := (1:ℝ))).sub hz).pow 2).div_const (2*t^2)
  refine (ENNReal.tendsto_ofReal hlim).limsup_eq.symm.trans_le (limsup_le_limsup ?_)
  filter_upwards [eventually_gt_atTop t] with n hn
  have h := window_lower ht hr (sub_nonneg.mpr hn.le) hl hc
  rw [sub_add_cancel] at h
  have hn' := ht.trans hn
  apply ENNReal.ofReal_le_ofReal
  dsimp [ratio]
  field_simp
  nlinarith only [h]

/-- The density is finite throughout the range used in the comparison. -/
theorem finite_delta {t r : ℝ} (hr : 0 < r) (ht : r ≤ t) :
    delta t r ≠ ∞ := (lt_of_le_of_lt (Gap.plane_A hr ht) ENNReal.ofReal_lt_top).ne

theorem small_limit {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ε : ℝ => (delta s ε).toReal) (𝓝[>] 0) (𝓝 (1/(2*s^2))) := by
  have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h1 : Tendsto (fun ε : ℝ => 2 / ((2*s-ε)^2 + ε^2/4)) (𝓝[>] 0)
      (𝓝 (1/(2*s^2))) := by
    have hden : Tendsto (fun ε : ℝ => (2*s-ε)^2+ε^2/4) (𝓝[>] 0) (𝓝 ((2*s)^2)) := by
      simpa using ((((tendsto_const_nhds (x := 2*s)).sub h0).pow 2).add ((h0.pow 2).div_const 4))
    have he : 1/(2*s^2) = 2/(2*s)^2 := by field_simp
    rw [he]
    exact (tendsto_const_nhds (x := (2:ℝ))).div hden (by positivity)
  have hb : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε ≤ s := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds hs)] with ε h h'
    exact ⟨h,h'.le⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [hb] with ε h
    have he := ENNReal.toReal_mono (finite_delta h.1 h.2) (area_lower hs h.1)
    rwa [ENNReal.toReal_ofReal (by positivity)] at he
  · filter_upwards [hb] with ε h
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (Gap.plane_A h.1 h.2)
    rwa [ENNReal.toReal_ofReal (by positivity)] at he

theorem counterexample {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    (delta 1 r).toReal < 1/(2*(1-r/2)^2) ∧
    Tendsto (fun ε : ℝ => (delta (1-r/2) ε).toReal) (𝓝[>] 0) (𝓝 (1/(2*(1-r/2)^2))) := by
  have hs : 0 < 1-r/2 := by linarith
  refine ⟨?_,small_limit hs⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (Gap.plane_A hr hr')
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  apply h.trans_lt
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_pos_of_pos hr]

end Broadcast.Plane
end
