import Broadcast.Sampling

/-! A for arbitrary locally finite real broadcasts, without any
uniform separation assumption. First take the mesh limit at fixed
window size. Only then let the window grow. -/
open Filter Topology Finset
open scoped ENNReal
noncomputable section
namespace Broadcast.Plane

theorem mesh_limit {n r t : ℝ} (hn : 0 < n) (hr : 0 < r) (hd : 80*r ≤ 2*t-r)
    {S : Finset Pt} (hc : ∀ p ∈ square (n+14*r), r ≤ ∑ q ∈ S, power t p q) :
    8*n^2 ≤ S.card*((2*t-r)^2+r^2/4) := by
  have hz (k : ℝ) : Tendsto (fun L : ℝ => k/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₁ : Tendsto (fun L : ℝ => 8*(n-1/L)^2) atTop (𝓝 (8*n^2)) := by
    simpa using (((tendsto_const_nhds (x := n)).sub (hz 1)).pow 2).const_mul 8
  have h₂ : Tendsto (fun L : ℝ => (S.card:ℝ)*((2*t-r+7/L)^2+r^2/4))
      atTop (𝓝 (S.card*((2*t-r)^2+r^2/4))) := by
    simpa using ((((tendsto_const_nhds (x := 2*t-r)).add (hz 7)).pow 2).add_const
      (r^2/4)).const_mul (S.card:ℝ)
  refine le_of_tendsto_of_tendsto h₁ h₂ ?_
  have hm : Tendsto (fun L : ℝ => L*r) atTop atTop := tendsto_id.atTop_mul_const hr
  have hk : Tendsto (fun L : ℝ => L*n) atTop atTop := tendsto_id.atTop_mul_const hn
  filter_upwards [separate_pixels S, eventually_gt_atTop 0,
    hm.eventually (eventually_ge_atTop 2),hk.eventually (eventually_ge_atTop 1)] with L hi hL hs hN
  have hb := sample_bound hL hn.le hr hd hs hi hc
  have hf : (L*n-1)^2 ≤ (⌊L*n⌋₊:ℝ)^2 := pow_le_pow_left₀ (by linarith)
    (by linarith only [Nat.lt_floor_add_one (L*n)]) _
  apply le_of_mul_le_mul_left _ (show 0 < L^2 by positivity)
  calc
    _ = 8*(L*n-1)^2 := by field_simp
    _ ≤ 8*(⌊L*n⌋₊:ℝ)^2 := by linarith only [hf]
    _ ≤ _ := hb
    _ = _ := by field_simp

theorem long_window {t r n : ℝ} (hr : 0 < r) (hd : 80*r ≤ 2*t-r)
    (hn : 0 < n) {T : Set Pt} (hl : Local T) (hc : Covers t r T) :
    8*n^2 ≤ (count T (n+14*r+t):ℝ)*((2*t-r)^2+r^2/4) := by
  have ht : 0 < t := by linarith
  have h := (covers_iff_windows ht.le hl).mp hc (n+14*r) (by positivity)
  rw [count,Set.ncard_eq_toFinset_card _ (hl _ (by positivity))]
  exact mesh_limit hn hr hd h

theorem long_bound {t r : ℝ} (hr : 0 < r) (hd : 80*r ≤ 2*t-r)
    {T : Set Pt} (hl : Local T) (hc : Covers t r T) :
    ENNReal.ofReal (2/((2*t-r)^2+r^2/4)) ≤ density T := by
  let D := (2*t-r)^2+r^2/4
  let k := 14*r+t
  have ht : 0 < t := by linarith
  have hd' : 0 < D := by unfold D; positivity
  have hk : 0 < k := by unfold k; positivity
  have hz : Tendsto (fun n : ℝ => k/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun n : ℝ => 2*(1-k/n)^2/D) atTop (𝓝 (2/D)) := by
    simpa only [sub_zero,one_pow,mul_one] using
      ((((tendsto_const_nhds (x := (1:ℝ))).sub hz).pow 2).const_mul 2).div_const D
  refine (ENNReal.tendsto_ofReal hlim).limsup_eq.symm.trans_le (limsup_le_limsup ?_)
  filter_upwards [eventually_gt_atTop k] with n hn
  have hn' := hk.trans hn
  have hw := long_window hr hd (sub_pos.mpr hn) hl hc
  rw [show n-k+14*r+t = n by dsimp [k]; ring] at hw
  apply ENNReal.ofReal_le_ofReal
  dsimp only [ratio]
  field_simp
  change 8*(n-k)^2 ≤ (count T n:ℝ)*D at hw
  nlinarith only [hw]

theorem exact_A {t r : ℝ} (hr : 0 < r) (hd : 80*r ≤ 2*t-r) :
    delta t r = ENNReal.ofReal (2/((2*t-r)^2+r^2/4)) :=
  le_antisymm (Gap.plane_A hr (by linarith)) (le_delta fun _ hl hc => long_bound hr hd hl hc)

end Broadcast.Plane
end
