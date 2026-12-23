import Broadcast.GridLattice
import Broadcast.Translate

/-! A fixed boundary margin is negligible relative to any recurrent
set of defects with positive upper density. -/
open Filter Topology
open scoped ENNReal
noncomputable section
namespace Broadcast.Long

theorem slack_exists {ι : Type*} {l : Filter ι} {x : ι → ℝ} {S Z : ι → ℕ}
    {d k a ε : ℝ} (hx : Tendsto x l atTop) (hd : 0 < d) (hk : 0 ≤ k) (ha : 0 < a)
    (hε : 0 < ε) (hs : ∀ b, 2/d < b → ∀ᶠ i in l, (S i:ℝ)/(4*(x i+k)^2) < b)
    (hz : ∃ᶠ i in l, a < (Z i:ℝ)/(4*(x i)^2)) :
    ∃ i, 0 < x i ∧ 40*((S i:ℝ)*d-8*(x i)^2) < (Z i:ℝ)*ε := by
  let b := 2/d + (a*ε/80)/d
  have hb : 2/d < b := lt_add_of_pos_right _ (by positivity)
  have hv : b*d=2+a*ε/80 := by unfold b; rw [add_mul,div_mul_cancel₀ _ hd.ne',div_mul_cancel₀ _ hd.ne']
  have hl : Tendsto (fun i => b*d*(1+k/x i)^2) l (𝓝 (b*d)) := by
    have h : Tendsto (fun i => k/x i) l (𝓝 0) := tendsto_const_nhds.div_atTop hx
    simpa using (((h.const_add 1).pow 2).const_mul (b*d))
  have hu := hl.eventually (eventually_lt_nhds
    (show b*d < 2+a*ε/40 by rw [hv]; linarith only [mul_pos ha hε]))
  obtain ⟨i,hi,hi',hu',hs'⟩ :=
    (hz.and_eventually ((hx.eventually (eventually_gt_atTop 0)).and (hu.and (hs b hb)))).exists
  rw [lt_div_iff₀ (by positivity)] at hi
  rw [div_lt_iff₀ (by positivity)] at hs'
  have hw : b*d*(x i+k)^2 < (2+a*ε/40)*(x i)^2 := by
    have h₀ := mul_lt_mul_of_pos_right hu' (show 0 < (x i)^2 by positivity)
    rw [mul_assoc,← mul_pow,add_mul (1:ℝ) (k/x i),one_mul,div_mul_cancel₀ _ hi'.ne'] at h₀
    exact h₀
  exact ⟨i,hi',by linarith only [hw,mul_lt_mul_of_pos_right hs' hd,mul_lt_mul_of_pos_right hi hε]⟩

end Broadcast.Long
namespace Broadcast.Grid

theorem recurrent {T Z : Set Pt} {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (ht : density T = 2/d) (hz : 0 < density Z) (k : ℕ) :
    ∃ n : ℕ, 0 < (n:ℝ) ∧
      40*(((sites T (n+k)).card:ℝ)*d-8*(n:ℝ)^2) < ((sites Z n).card:ℝ)*ε := by
  obtain ⟨a,ha,hz'⟩ := exists_between hz
  apply Long.slack_exists (l:=atTop) (x:=fun n : ℕ => (n:ℝ)) (k:=(k:ℝ)) tendsto_natCast_atTop_atTop
    hd (by positivity) ha hε
  · intro b hb
    rw [← ht] at hb
    have hs := eventually_lt_of_limsup_lt hb (ratio_bound T)
    simpa only [ratio,Nat.cast_add] using (tendsto_add_atTop_nat k).eventually hs
  · exact frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le _ (ratio_nonneg Z)) hz'

end Broadcast.Grid
namespace Broadcast.Plane

theorem recurrent {T Z : Set Pt} {d ε k a : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (ht : density T = ENNReal.ofReal (2/d)) (ha : 0 < a)
    (hz : Tendsto (ratio Z) atTop (𝓝 a)) (hk : 0 ≤ k) :
    ∃ n : ℝ, 0 < n ∧ 40*((count T (n+k):ℝ)*d-8*n^2) < (count Z n:ℝ)*ε := by
  apply Long.slack_exists (l:=atTop) (x:=id) (k:=k) tendsto_id hd hk (half_pos ha) hε
  · intro b hb
    have hp := lt_trans (by positivity) hb
    have hs := eventually_lt_of_limsup_lt
      (ht.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hp).mpr hb))
    filter_upwards [(tendsto_atTop_add_const_right atTop k tendsto_id).eventually hs] with i hi
    exact (ENNReal.ofReal_lt_ofReal_iff hp).mp hi
  · exact (hz.eventually (eventually_gt_nhds (half_lt_self ha))).frequently

end Broadcast.Plane
end
