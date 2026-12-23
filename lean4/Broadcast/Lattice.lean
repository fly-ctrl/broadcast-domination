import Broadcast.Area

/-! A direct half-open fundamental-cell proof, for arbitrary real generators.
No assumptions about equidistribution or attainment of a density. -/

open MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
namespace Broadcast.Plane

def embed (p : Grid.Pt) : Pt := (p.1,p.2)

theorem embed_injective : Function.Injective embed := by
  intro p q h
  simpa [embed, Prod.ext_iff] using h

theorem embed_box {n : ℕ} {p : Grid.Pt} : embed p ∈ square n ↔ p ∈ Grid.box n := by
  rw [square_mem, Grid.mem_box]
  dsimp [embed]
  norm_cast

def lattice (A B : Pt) := Set.range fun z : Grid.Pt => mat A B (embed z)

theorem mem_lattice {A B p : Pt} : p ∈ lattice A B ↔
    ∃ i j : ℤ, (A.1*i + B.1*j, A.2*i + B.2*j) = p := by
  simp [lattice, mat_apply, embed, Prod.exists]

theorem mat_bij {A B : Pt} (hd : det A B ≠ 0) : Function.Bijective (mat A B) := by
  have h : IsUnit (LinearMap.det (mat A B)) := isUnit_iff_ne_zero.mpr (by rwa [mat_det])
  have he : (LinearMap.equivOfIsUnitDet h : Pt → Pt) = mat A B :=
    funext fun x => LinearMap.equivOfIsUnitDet_apply h x
  rw [← he]
  exact (LinearMap.equivOfIsUnitDet h).bijective

def unitCell : Set Pt := Set.Ico 0 1 ×ˢ Set.Ico 0 1
def tile (A B p : Pt) := (p + ·) '' (mat A B '' unitCell)

theorem volume_haar : (volume : Measure Pt).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

theorem tile_area (A B p : Pt) : volume (tile A B p) = ENNReal.ofReal |det A B| := by
  let _ := volume_haar
  rw [tile, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, mat_det, unitCell,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
  simp

theorem tile_measurable {A B : Pt} (hd : det A B ≠ 0) (p : Pt) :
    MeasurableSet (tile A B p) := by
  have hc : Continuous (p + ·) := continuous_const.add continuous_id
  apply (hc.measurableEmbedding (fun _ _ h => add_left_cancel h)).measurableSet_image'
  apply ((mat A B).continuous_of_finiteDimensional.measurableEmbedding (mat_bij hd).1).measurableSet_image'
  exact measurableSet_Ico.prod measurableSet_Ico

theorem decomposition {A B : Pt} (hd : det A B ≠ 0) (x : Pt) :
    ∃ p ∈ lattice A B, ∃ f ∈ unitCell, p + mat A B f = x := by
  obtain ⟨w,rfl⟩ := (mat_bij hd).2 x
  refine ⟨_, ⟨(⌊w.1⌋,⌊w.2⌋),rfl⟩, (Int.fract w.1, Int.fract w.2),
    ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩, ?_⟩
  rw [← map_add]
  congr 1
  ext <;> simp [embed, add_comm, Int.fract_add_floor]

private theorem floor_unit {i : ℤ} {a : ℝ} (h : a ∈ Set.Ico (0:ℝ) 1) :
    ⌊(i:ℝ)+a⌋ = i := Int.floor_eq_iff.mpr ⟨le_add_of_nonneg_right h.1,
      add_lt_add_right h.2 _⟩

theorem tile_disjoint {A B : Pt} (hd : det A B ≠ 0) :
    (lattice A B).PairwiseDisjoint (tile A B) := by
  rintro p ⟨i,rfl⟩ q ⟨j,rfl⟩ hne
  apply Set.disjoint_left.mpr
  rintro x ⟨_,⟨u,hu,rfl⟩,rfl⟩ ⟨_,⟨v,hv,rfl⟩,hx⟩
  change mat A B (embed j) + mat A B v = mat A B (embed i) + mat A B u at hx
  rw [← map_add, ← map_add] at hx
  have he := (mat_bij hd).1 hx
  have h₁ := congrArg (fun w : Pt => ⌊w.1⌋) he
  have h₂ := congrArg (fun w : Pt => ⌊w.2⌋) he
  dsimp [embed] at h₁ h₂
  rw [floor_unit hv.1, floor_unit hu.1] at h₁
  rw [floor_unit hv.2, floor_unit hu.2] at h₂
  exact hne (by rw [show j = i from Prod.ext h₁ h₂])

def margin (A B : Pt) := |A.1| + |B.1| + |A.2| + |B.2|

theorem margin_nn (A B : Pt) : 0 ≤ margin A B := by unfold margin; positivity

private theorem coord_bound {a b x y : ℝ}
    (hx : x ∈ Set.Ico (0:ℝ) 1) (hy : y ∈ Set.Ico (0:ℝ) 1) :
    |a*x+b*y| ≤ |a|+|b| := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hx.1, abs_of_nonneg hy.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hx.2.le)
    (mul_le_of_le_one_right (abs_nonneg _) hy.2.le)

theorem tile_bound {A B p x : Pt} (h : x ∈ tile A B p) :
    |x.1-p.1| ≤ margin A B ∧ |x.2-p.2| ≤ margin A B := by
  obtain ⟨_,⟨u,hu,rfl⟩,rfl⟩ := h
  simp only [mat_apply, Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
  unfold margin
  exact ⟨(coord_bound hu.1 hu.2).trans (by linarith [abs_nonneg A.2,abs_nonneg B.2]),
    (coord_bound hu.1 hu.2).trans (by linarith [abs_nonneg A.1,abs_nonneg B.1])⟩

theorem near_square {x p : Pt} {n k : ℝ} (h : x ∈ square n)
    (h₁ : |x.1-p.1| ≤ k) (h₂ : |x.2-p.2| ≤ k) : p ∈ square (n+k) := by
  rw [square_mem] at h ⊢
  rw [abs_le] at h₁ h₂
  rcases h with ⟨⟨_,_⟩,⟨_,_⟩⟩
  constructor <;> constructor <;> linarith

theorem tiles_area {A B : Pt} (hd : det A B ≠ 0)
    {s : Finset Pt} (hs : (s : Set Pt) ⊆ lattice A B) :
    volume (⋃ p ∈ s, tile A B p) = ENNReal.ofReal (s.card * |det A B|) := by
  rw [measure_biUnion_finset ((tile_disjoint hd).subset hs) (fun p _ => tile_measurable hd p)]
  simp [tile_area, ENNReal.ofReal_mul]


def Local (T : Set Pt) : Prop := ∀ n : ℝ, 0 ≤ n → (T ∩ square n).Finite

def count (T : Set Pt) (n : ℝ) := (T ∩ square n).ncard

def ratio (T : Set Pt) (n : ℝ) : ℝ := (count T n : ℝ) / (4 * n^2)

/-- Extended nonnegative values allow superquadratic growth. -/
def density (T : Set Pt) : ℝ≥0∞ := limsup (fun n => ENNReal.ofReal (ratio T n)) atTop

theorem packing {A B : Pt} (hd : det A B ≠ 0) {s : Finset Pt} {n : ℝ}
    (hn : 0 ≤ n) (hs : (s : Set Pt) ⊆ lattice A B ∩ square n) :
    (s.card:ℝ) * |det A B| ≤ 4*(n+margin A B)^2 := by
  have hsub : (⋃ p ∈ s, tile A B p) ⊆ square (n + margin A B) := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := Set.mem_iUnion₂.mp hx
    have hb := tile_bound hx
    rw [abs_sub_comm x.1, abs_sub_comm x.2] at hb
    exact near_square (hs hp).2 hb.1 hb.2
  have h := measure_mono (μ := volume) hsub
  rw [tiles_area hd (hs.trans Set.inter_subset_left),
    square_area (add_nonneg hn (margin_nn A B)), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h

theorem lattice_local {A B : Pt} (hd : det A B ≠ 0) : Local (lattice A B) := by
  intro n hn
  by_contra h
  obtain ⟨m,hm⟩ := exists_nat_gt (4*(n+margin A B)^2 / |det A B|)
  obtain ⟨s,hs,he⟩ := Set.Infinite.exists_subset_card_eq h m
  rw [div_lt_iff₀ (abs_pos.mpr hd), ← he] at hm
  exact hm.not_ge (packing hd hn hs)

theorem count_upper {A B : Pt} (hd : det A B ≠ 0) {n : ℝ} (hn : 0 ≤ n) :
    (count (lattice A B) n:ℝ) * |det A B| ≤ 4*(n+margin A B)^2 := by
  rw [count, Set.ncard_eq_toFinset_card _ (lattice_local hd n hn)]
  exact packing hd hn (by simp)

theorem count_lower {A B : Pt} (hd : det A B ≠ 0) {n : ℝ}
    (hn : 0 ≤ n) : 4*n^2 ≤ (count (lattice A B) (n+margin A B):ℝ) * |det A B| := by
  have hf := lattice_local hd (n+margin A B) (add_nonneg hn (margin_nn A B))
  have hs : square n ⊆ ⋃ p ∈ hf.toFinset, tile A B p := by
    intro x hx
    obtain ⟨p,hp,f,hf',hx'⟩ := decomposition hd x
    have ht : x ∈ tile A B p := ⟨_,⟨f,hf',rfl⟩,hx'⟩
    have hb := tile_bound ht
    exact Set.mem_iUnion₂.mpr ⟨p, hf.mem_toFinset.mpr ⟨hp,near_square hx hb.1 hb.2⟩,ht⟩
  have h := measure_mono (μ := volume) hs
  rw [square_area hn, tiles_area hd (by simp), ENNReal.ofReal_le_ofReal_iff (by positivity),
    ← Set.ncard_eq_toFinset_card _ hf] at h
  exact h

theorem lattice_limit {A B : Pt} (hd : det A B ≠ 0) :
    Tendsto (ratio (lattice A B)) atTop (𝓝 (1 / |det A B|)) := by
  let k := margin A B
  have hk : 0 ≤ k := margin_nn _ _
  have hd' := abs_pos.mpr hd
  have hz : Tendsto (fun n : ℝ => k / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlo : Tendsto (fun n : ℝ => (1-k/n)^2 / |det A B|) atTop (𝓝 (1 / |det A B|)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub hz).pow 2).div_const |det A B|
  have hhi : Tendsto (fun n : ℝ => (1+k/n)^2 / |det A B|) atTop (𝓝 (1 / |det A B|)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).add hz).pow 2).div_const |det A B|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop k] with n hn
    have hn' := hk.trans_lt hn
    have h := count_lower hd (sub_nonneg.mpr hn.le)
    rw [show n-k+margin A B = n by dsimp [k]; ring] at h
    dsimp [ratio]
    field_simp
    nlinarith only [h]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h := count_upper hd hn.le
    dsimp [ratio,k]
    field_simp
    nlinarith only [h]

theorem lattice_density {A B : Pt} (hd : det A B ≠ 0) :
    density (lattice A B) = ENNReal.ofReal (1 / |det A B|) :=
  (ENNReal.tendsto_ofReal (lattice_limit hd)).limsup_eq

end Broadcast.Plane
end
