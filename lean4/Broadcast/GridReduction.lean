import Broadcast.Periods
/-! Section 2. Reduction to periodic sets at the level of lower density.
Use the actual translated sites in the plane of the grid, not counts
with multiplicity at their wrapped representatives. -/
open Filter Topology
noncomputable section
namespace Broadcast.Grid
variable {T : Set Pt} {n t r : ℕ}

def lowerDensity (T : Set Pt) := liminf (ratio T) atTop
def periodicDelta (t r : ℕ) :=
  sInf {d | ∃ T, DoublyPeriodic T ∧ Covers t r T ∧ density T=d}

theorem lowerDensity_le (T : Set Pt) : lowerDensity T ≤ density T :=
  liminf_le_limsup (ratio_bound T)
    (show IsBoundedUnder (· ≥ ·) atTop (ratio T) from
      ⟨0,eventually_map.mpr (Eventually.of_forall (ratio_nonneg T))⟩)

theorem Repeats.periodic (h : Repeats n T) (hn : 0<n) : DoublyPeriodic T := by
  have hw (x : ℤ) : wrap1 n (x+2*(n:ℤ))=wrap1 n x := by
    rw [wrap1,wrap1,add_right_comm x,Int.add_emod_right]
  refine ⟨(2*n,0),(0,2*n),by simp [det,hn.ne'],?_,?_⟩
  · intro p
    rw [← h,← h p];simp [wrap,hw]
  · intro p
    rw [← h,← h p];simp [wrap,hw]

theorem periodicDelta_le (hp : DoublyPeriodic T) (hv : Covers t r T) :
    periodicDelta t r ≤ density T := by
  apply csInf_le _ (show density T ∈ {d | ∃ S, DoublyPeriodic S ∧ Covers t r S ∧ density S=d}
    from ⟨T,hp,hv,rfl⟩)
  exact ⟨0,fun d ⟨U,_,_,he⟩ => he ▸ density_nonneg U⟩

theorem finite_reduction (hv : Covers t r T) (hn : 0<n) :
    periodicDelta t r * (box n).card ≤ ((sites T (n+t)).card:ℝ) := by
  have hr := repeatBox_repeats T n t
  have hd := periodicDelta_le (hr.periodic hn) (repeatBox_covers hn hv)
  rw [density_period hn hr,le_div_iff₀ (by rw [box_card]; positivity)] at hd
  exact hd.trans (by exact_mod_cast repeatBox_card T n t)

theorem le_lowerDensity {c : ℝ} (h : ∀ n : ℕ, 0<n →
    c * (box n).card ≤ ((sites T (n+t)).card:ℝ)) : c ≤ lowerDensity T := by
  have hs : Tendsto (fun n : ℕ => (t:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => c*(1-(t:ℝ)/n)^2) atTop (𝓝 c) := by
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).sub hs).pow 2).const_mul c
  refine hl.liminf_eq.ge.trans (liminf_le_liminf ?_ hl.isBoundedUnder_ge
    (ratio_bound T).isCoboundedUnder_ge)
  filter_upwards [eventually_gt_atTop t] with n hn
  have he := h _ (show 0<n-t by omega)
  rw [Nat.sub_add_cancel hn.le,box_card] at he
  push_cast [Nat.cast_sub hn.le] at he
  change c*(1-(t:ℝ)/n)^2 ≤ ratio T n
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [ratio,le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) he
  field_simp

theorem reduction_lower (hv : Covers t r T) : periodicDelta t r ≤ lowerDensity T :=
  le_lowerDensity (t:=t) fun _ hn => finite_reduction hv hn

theorem periodic_limit (hn : 0<n) (ht : Repeats n T) :
    Tendsto (ratio T) atTop (𝓝 (((sites T n).card:ℝ) / (box n).card)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ (density_period hn ht).le
    (ratio_bound T) ⟨0,eventually_map.mpr (Eventually.of_forall (ratio_nonneg T))⟩
  apply le_lowerDensity (t:=n)
  intro m _
  have hh := Finset.sum_le_sum (s := box n) fun d hd => (visits_move T 0 hd m).1
  simp only [visits_zero,zero_add,Finset.sum_const,smul_eq_mul,sum_visits hn ht] at hh
  have hpos : (0:ℝ)<(box n).card := by rw [box_card];positivity
  rw [div_mul_eq_mul_div,div_le_iff₀ hpos,mul_comm,mul_comm ((sites T (m+n)).card : ℝ)]
  exact_mod_cast hh

theorem DoublyPeriodic.limit (h : DoublyPeriodic T) : Tendsto (ratio T) atTop (𝓝 (density T)) := by
  obtain ⟨n,hn,ht⟩ := h.square
  rw [density_period hn ht];exact periodic_limit hn ht

theorem periodic_reduction (hv : Covers t r T) :
    delta t r = periodicDelta t r ∧
    delta t r ≤ lowerDensity T ∧ lowerDensity T ≤ density T := by
  have he : delta t r = periodicDelta t r := by
    apply le_antisymm
    · have hn : 0<(1:ℕ) := by decide
      have hp := (repeatBox_repeats T 1 t).periodic hn
      apply le_csInf (show {d | ∃ U, DoublyPeriodic U ∧ Covers t r U ∧ density U=d}.Nonempty from
        ⟨_,_,hp,repeatBox_covers hn hv,rfl⟩)
      rintro _ ⟨U,_,hu,rfl⟩; exact delta_le hu
    · exact le_delta hv fun _ hu => (reduction_lower hu).trans (lowerDensity_le _)
  exact ⟨he,he.le.trans (reduction_lower hv),lowerDensity_le T⟩

end Broadcast.Grid
end
