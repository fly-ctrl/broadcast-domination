import Broadcast.Reduction
/-! Arbitrary translated lattices in the original coordinates. Limits
and local finiteness are transported with an explicit window margin. -/
open Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Broadcast.Plane
variable {U V x p : Pt} {n t r d : ℝ} {T : Set Pt}

def shift (p : Pt) (T : Set Pt) := (p+·) '' T

@[simp] theorem shift_zero (T : Set Pt) : shift 0 T = T := by simp [shift]
@[simp] theorem shift_cancel (p : Pt) (T : Set Pt) : shift (-p) (shift p T) = T := by
  ext; simp [shift]

theorem size_nn (x : Pt) : 0 ≤ size x := (abs_nonneg _).trans (le_max_left ..)

theorem shift_square (p : Pt) (h : x ∈ square n) : p+x ∈ square (n+size p) := by
  rw [square_mem] at *
  simp only [Prod.fst_add,Prod.snd_add]
  have h₁ := abs_le.mp (show |p.1| ≤ size p from le_max_left ..)
  have h₂ := abs_le.mp (show |p.2| ≤ size p from le_max_right ..)
  constructor <;> constructor <;> linarith

theorem Local.shifted (h : Local T) (p : Pt) : Local (shift p T) := by
  intro n hn
  have hf := h (n+size (-p)) (add_nonneg hn (size_nn _))
  apply (hf.image (p+·)).subset
  rintro _ ⟨⟨x,hx,rfl⟩,hp⟩
  exact ⟨x,⟨hx,by simpa using shift_square (-p) hp⟩,rfl⟩

theorem shift_count (h : Local T) (p : Pt) (hn : 0 ≤ n) :
    count T n ≤ count (shift p T) (n+size p) :=
  ncard_le_ncard_of_injOn (p+·)
    (fun _ hx => ⟨mem_image_of_mem _ hx.1,shift_square p hx.2⟩)
    (fun _ _ _ _ hh => add_left_cancel hh) (h.shifted p _ (add_nonneg hn (size_nn _)))

theorem adjusted_limit (h : Tendsto (ratio T) atTop (𝓝 d)) (c : ℝ) :
    Tendsto (fun n : ℝ => (count T (n+c):ℝ)/(4*n^2)) atTop (𝓝 d) := by
  have he : Tendsto (fun n : ℝ => ratio T (n+c)) atTop (𝓝 d) :=
    h.comp (tendsto_atTop_add_const_right _ c tendsto_id)
  have hz : Tendsto (fun n : ℝ => c/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hh := he.mul (((tendsto_const_nhds (x := (1:ℝ))).add hz).pow 2)
  simp only [add_zero,one_pow,mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with n hn
  rw [max_lt_iff] at hn
  have hc : 0 < n+c := by linarith
  have hp := hn.1
  simp only [ratio]
  field_simp

theorem shift_limit (hl : Local T) (h : Tendsto (ratio T) atTop (𝓝 d)) (p : Pt) :
    Tendsto (ratio (shift p T)) atTop (𝓝 d) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (adjusted_limit h (-size p))
    (adjusted_limit h (size (-p))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (size p)] with n hn
    have he := shift_count hl p (show 0 ≤ n + -size p by linarith)
    rw [add_assoc,neg_add_cancel,add_zero] at he
    exact div_le_div_of_nonneg_right (by exact_mod_cast he) (by positivity)
  · filter_upwards [eventually_ge_atTop 0] with n hn
    have he := shift_count (hl.shifted p) (-p) hn
    rw [shift_cancel] at he
    exact div_le_div_of_nonneg_right (by exact_mod_cast he) (by positivity)

theorem shift_density (p : Pt) (hd : det U V ≠ 0) :
    density (shift p (lattice U V)) = ENNReal.ofReal (1/|det U V|) :=
  (ENNReal.tendsto_ofReal (shift_limit (lattice_local hd) (lattice_limit hd) p)).limsup_eq

theorem Covers.shifted (h : Covers t r T) (p : Pt) : Covers t r (shift p T) := by
  classical
  intro x
  obtain ⟨s,hs,hh⟩ := h (x-p)
  refine ⟨s.image (p+·),?_,?_⟩
  · intro _ hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    exact mem_image_of_mem _ (hs _ hv)
  · rw [Finset.sum_image (fun _ _ _ _ e => add_left_cancel e)]
    apply hh.trans_eq
    apply Finset.sum_congr rfl
    intro v _
    simp only [power,dist,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,sub_add_eq_sub_sub]

theorem covers_shift : Covers t r (shift p T) ↔ Covers t r T :=
  ⟨fun h => by simpa using h.shifted (-p), fun h => h.shifted p⟩

theorem xy_image (U V : Pt) : xy '' lattice U V = lattice (xy U) (xy V) := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩; exact xy_lattice hp
  · rintro ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,xy_mat U V _⟩

theorem image_covers : Covers t r (xy '' T) ↔ ∀ x, Served t r T x := by
  classical
  constructor
  · intro h x
    obtain ⟨s,hs,hh⟩ := h (xy x)
    refine ⟨s.image uv,?_,?_⟩
    · intro _ hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨a,ha,rfl⟩ := hs _ hv
      simpa
    · rw [Finset.sum_image uv_inj.injOn]
      exact hh.trans_eq (Finset.sum_congr rfl fun v _ => by rw [power,← dist_uv,uv_xy])
  · intro h x
    obtain ⟨s,hs,hh⟩ := h (uv x)
    refine ⟨s.image xy,?_,?_⟩
    · intro _ hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      exact mem_image_of_mem _ (hs _ hv)
    · rw [Finset.sum_image xy_inj.injOn]
      exact hh.trans_eq (Finset.sum_congr rfl fun v _ => by rw [power,← dist_uv,uv_xy])

end Broadcast.Plane
end
