import Broadcast.RawTwo
import Broadcast.FiniteLines
import Broadcast.Stability
/-! §13. The restriction to periodic minimizers matters. One extra
tower preserves the density and destroys all nonzero periods. -/
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Broadcast.Grid

theorem insert_limit {T : Set Pt} (h : DoublyPeriodic T) {p : Pt} (hp : p∉T) :
    Tendsto (ratio (insert p T)) atTop (𝓝 (density T)) := by
  have he : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => ratio T n+1/(4*(n:ℝ)^2)) atTop (𝓝 (density T)) := by
    have hs : Tendsto (fun n : ℕ => (1:ℝ)/(4*(n:ℝ)^2)) atTop (𝓝 0) := by
      have hk := (he.pow 2).div_const (4:ℝ)
      rw [zero_pow (by decide : 2≠0),zero_div] at hk
      exact hk.congr (fun n => by ring)
    simpa only [add_zero] using h.limit.add hs
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (p.1.natAbs+p.2.natAbs)] with n hn
  have hb : p ∈ box n := by rw [mem_box];omega
  have hr : sites (insert p T) n = insert p (sites T n) := by
    ext x
    simp only [mem_sites,mem_insert,Set.mem_insert_iff]
    by_cases h : x=p
    · subst x; simp [hb]
    · simp [h]
  rw [ratio,ratio,hr,card_insert_of_notMem (by simp [hp]),Nat.cast_add,Nat.cast_one,add_div]

theorem insert_period {n : ℕ} {T : Set Pt} (hn : 0<n) (ha : AxisPeriods n T)
    {p : Pt} (hp : p∉T) {v : Pt} (hv : IsPeriod (insert p T) v) : v=0 := by
  have h : p+n • v ∈ insert p T :=
    ((show IsPeriod (insert p T) (n • v) from by simpa using hv.mult n) p).mpr (by simp)
  rcases Set.mem_insert_iff.mp h with he|ht
  · have he' : n • v = 0 := add_left_cancel (he.trans (add_zero p).symm)
    simpa [Prod.ext_iff,hn.ne'] using he'
  · exact False.elim (hp ((ha.all v p).mp ht))

theorem nonperiodic33 :
    let T := insert ((1,0):Pt) (cyclic 17 4 {0,3,10})
    Covers 3 3 T ∧ density T=delta 3 3 ∧
      (∀ v, IsPeriod T v → v=0) ∧
      (∀ s, density (exceptions T model17 s)=0) := by
  let S := cyclic 17 4 {0,3,10}
  let T := insert ((1,0):Pt) S
  have hp : ((1,0):Pt)∉S := by simp [S,cyclic,res]
  have hc : Covers 3 3 T := by
    intro p
    obtain ⟨s,hs,h⟩ := mod17.1 p
    exact ⟨s,fun q hq => Set.mem_insert_of_mem _ (hs q hq),h⟩
  have hd : density T=delta 3 3 :=
    (insert_limit (cyclic_periodic (by decide : 0<17) _ _) hp).limsup_eq.trans
      (mod17.2.trans exact33.symm)
  refine ⟨hc,hd,fun v => insert_period (by decide : 0<17) (strip_axes ..) hp,fun s => ?_⟩
  have h := stability33 hc s
  rw [hd,exact33] at h
  norm_num at h
  exact h.antisymm (density_nonneg _)

end Broadcast.Grid
end
