import Broadcast.PeriodicLimit
/-! Section 2 in the plane. A finite box, repeated with its entire
margin, preserves all suppliers simultaneously. No limit of the
original densities is assumed. -/
open Filter Topology Finset
open scoped Classical ENNReal
noncomputable section
namespace Broadcast.Plane

def lowerDensity (T : Set Pt) := liminf (fun n => ENNReal.ofReal (ratio T n)) atTop
def periodicDelta (t r : ℝ) :=
  sInf {d | ∃ T, Local T ∧ DoublyPeriodic T ∧ Covers t r T ∧ density T=d}

def side₁ (n : ℝ) : Pt := (2*n,0)
def side₂ (n : ℝ) : Pt := (0,2*n)
variable {n t r : ℝ} {T : Set Pt}

theorem side_det (n : ℝ) : det (side₁ n) (side₂ n) = 4*n^2 := by
  simp [det,side₁,side₂];ring

theorem side_ne (hn : 0<n) : det (side₁ n) (side₂ n) ≠ 0 := by
  rw [side_det];positivity

theorem wrap_square (hn : 0<n) (x : Pt) :
    ∃ p∈lattice (side₁ n) (side₂ n), x-p∈square n := by
  obtain ⟨p,hp,u,hu,he⟩ := decomposition (side_ne hn) (x+(n,n))
  refine ⟨p,hp,?_⟩
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := hu
  simp only [mat_apply,side₁,side₂,Prod.ext_iff,Prod.fst_add,Prod.snd_add,
    zero_mul,add_zero,zero_add] at he
  rw [square_mem]
  simp only [Prod.fst_sub,Prod.snd_sub]
  constructor <;> constructor <;> nlinarith [he.1,he.2]

theorem repeated_covers (hl : Local T) (ht : 0≤t) (hv : Covers t r T) (hn : 0<n) :
    Covers t r (replicateCell (side₁ n) (side₂ n) (hl (n+t) (add_nonneg hn.le ht)).toFinset) := by
  intro x
  obtain ⟨p,hp,hx⟩ := wrap_square hn x
  have hh := (covers_iff_windows ht hl).mp hv n hn.le (x-p) hx
  refine ⟨(hl (n+t) (add_nonneg hn.le ht)).toFinset.image (·+p),?_,?_⟩
  · intro q hq
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
    exact ⟨z,hz,p,hp,rfl⟩
  rw [sum_image (fun _ _ _ _ he => add_right_cancel he)]
  refine hh.trans_eq (sum_congr rfl ?_)
  intro z _
  simp only [power,dist,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
  rw [show x.1-p.1-z.1=x.1-(z.1+p.1) by ring,show x.2-p.2-z.2=x.2-(z.2+p.2) by ring]

theorem finite_reduction (hl : Local T) (ht : 0≤t) (hv : Covers t r T) (hn : 0<n) :
    periodicDelta t r ≤ ENNReal.ofReal ((count T (n+t):ℝ)/(4*n^2)) := by
  let W := (hl (n+t) (add_nonneg hn.le ht)).toFinset
  have hd := side_ne hn
  have hh : periodicDelta t r ≤ density (replicateCell (side₁ n) (side₂ n) W) :=
    sInf_le (show _ ∈ {d | ∃ S, Local S ∧ DoublyPeriodic S ∧ Covers t r S ∧ density S=d} from
      ⟨_,cell_local hd W,cell_periodic hd W,repeated_covers hl ht hv hn,rfl⟩)
  refine hh.trans ((cell_bound hd W).trans_eq ?_)
  rw [side_det,abs_of_pos (by positivity),count,Set.ncard_eq_toFinset_card _ (hl _ (add_nonneg hn.le ht))]

theorem reduction_lower (hl : Local T) (ht : 0≤t) (hv : Covers t r T) :
    periodicDelta t r ≤ lowerDensity T := by
  have hf : periodicDelta t r ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (finite_reduction hl ht hv (by norm_num : (0:ℝ)<1))
  let c := (periodicDelta t r).toReal
  have hz : Tendsto (fun n : ℝ => t/n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun n : ℝ => c*(1-t/n)^2) atTop (𝓝 c) := by
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).sub hz).pow 2).const_mul c
  have h := (ENNReal.tendsto_ofReal hlim).liminf_eq
  rw [show ENNReal.ofReal c=periodicDelta t r from ENNReal.ofReal_toReal hf] at h
  refine h.ge.trans (liminf_le_liminf ?_)
  filter_upwards [eventually_gt_atTop t] with n hn
  have hn' := ht.trans_lt hn
  have hk := finite_reduction hl ht hv (sub_pos.mpr hn)
  rw [sub_add_cancel,ENNReal.le_ofReal_iff_toReal_le hf (by positivity),
    le_div_iff₀ (by have := sub_pos.mpr hn; positivity)] at hk
  apply ENNReal.ofReal_le_ofReal
  rw [ratio,le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hk
  dsimp [c];field_simp

theorem lowerDensity_le (T : Set Pt) : lowerDensity T ≤ density T := liminf_le_limsup

theorem periodic_reduction (ht : 0≤t) : delta t r = periodicDelta t r := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨S,hl,_,hc,rfl⟩
    exact delta_le hl hc
  · exact le_delta fun S hl hc => (reduction_lower hl ht hc).trans (lowerDensity_le S)

theorem lower_bound_all (hl : Local T) (ht : 0≤t) (hv : Covers t r T) :
    delta t r ≤ lowerDensity T ∧ lowerDensity T ≤ density T :=
  ⟨(periodic_reduction ht).le.trans (reduction_lower hl ht hv),lowerDensity_le T⟩

end Broadcast.Plane
end
