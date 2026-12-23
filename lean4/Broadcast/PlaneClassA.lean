import Broadcast.MeshSteps
/-! Rigidity in the plane for arbitrary real parameters and period
directions. Both possible orientations are handled simultaneously. -/
open Filter Topology Finset
noncomputable section
namespace Broadcast.Plane
open Long
variable {t r : ℝ} {T : Set Pt} {p : Pt}

theorem Local.hit (hl : Local T) (p : Pt) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), close_to T p (3*b) → p ∈ uv '' T := by
  let q := xy p
  have hs : 0 ≤ size q+2 := by linarith only [size_nn q]
  let S := hl (size q+2) hs
  have ht : Tendsto (fun b : ℝ => 3*b) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul 3
  have hv : ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ u ∈ S.toFinset, boxDist (uv u) p ≤ 3*b → uv u=p := by
    rw [eventually_all_finset]
    intro u _
    by_cases hu : uv u=p
    · exact Eventually.of_forall fun _ _ => hu
    have hd : 0 < boxDist (uv u) p := by
      by_contra! hh
      rw [boxDist_le] at hh
      exact hu (Prod.ext (by linarith) (by linarith))
    exact (ht.eventually (eventually_lt_nhds hd)).mono (fun _ hh h => False.elim (hh.not_ge h))
  filter_upwards [hv,ht.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))] with b hv hb
  rintro ⟨u,hu,hh⟩
  have hd : dist u q < 1 := by rw [← dist_uv,show uv q=p from uv_xy p]; exact hh.trans_lt hb
  have h₁ : |q.1| ≤ size q := le_max_left ..
  have h₂ : |q.2| ≤ size q := le_max_right ..
  have hh' : u ∈ square (size q+2) := by
    rw [square_mem]
    unfold dist at hd
    rw [abs_le] at h₁ h₂
    have ha := abs_lt.mp (show |u.1-q.1|<1 by linarith only [hd,abs_nonneg (u.2-q.2)])
    have hc := abs_lt.mp (show |u.2-q.2|<1 by linarith only [hd,abs_nonneg (u.1-q.1)])
    constructor <;> constructor <;> linarith
  exact ⟨u,hu,hv u (S.mem_toFinset.mpr ⟨hu,hh'⟩) hh⟩

namespace LongOpt
variable (h : LongOpt t r T)
include h

theorem incident (hp : p ∈ T) (i j : Bool) :
    ∃ s, Incident (uv '' T) (uv p) (2*t-r) (orient s (r/2)) (orient s (r/2)) i j := by
  have hs : ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ s, let u := uv p+orient i (2*t-r,orient s (r/2))
      let v := uv p+orient j (-orient s (r/2),2*t-r)
      (close_to T u (3*b) → u ∈ uv '' T) ∧ (close_to T v (3*b) → v ∈ uv '' T) := by
    rw [eventually_all]
    intro s
    exact (h.hl.hit _).and (h.hl.hit _)
  have hb : ∀ᶠ b in 𝓝[>] (0:ℝ), 0<b ∧ b<r/8 :=
    (show ∀ᶠ b in 𝓝[>] (0:ℝ), 0<b from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by have := h.hr; positivity)))
  obtain ⟨b,hh,hb',hr⟩ := (hs.and hb).exists
  obtain ⟨s,hu,hv⟩ := h.near hp i j hb' (by linarith)
  exact ⟨s,(hh s).1 hu,(hh s).2 hv⟩

omit h in
theorem widths (hr : 0 < r) (s : Bool) :
    Widths r (r^2/4) (orient s (r/2)) (orient s (r/2)) := by
  constructor
  · cases s <;> simp [orient,abs_of_pos (show 0<r/2 by positivity)]
  · cases s <;> simp [orient] <;> ring

theorem net : CornerNet (uv '' T) (2*t-r) r (r^2/4) (2*t-r) := by
  have := h.hr
  have := h.hd
  refine ⟨by positivity,by linarith,by linarith,by linarith,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hn
    rw [dist_uv]
    exact h.apart hp hq (fun h => hn (by rw [h]))
  · rintro _ ⟨p,hp,rfl⟩ i j
    obtain ⟨s,hs⟩ := h.incident hp i j
    exact ⟨_,_,widths h.hr s,hs⟩

theorem tilted : Orbit T (Test.shape₁ t r) := by
  obtain ⟨S,hs,hc⟩ := h.hc 0
  obtain ⟨p,hp,_⟩ := exists_ne_zero_of_sum_ne_zero (h.hr.trans_le hc).ne'
  obtain ⟨s,hi⟩ := h.incident (hs p hp) false false
  have he := h.net.rigid (Set.mem_image_of_mem _ (hs p hp)) (widths h.hr s) hi
  exact CornerNet.to_orbit he (CornerNet.mirror _ _ _ s)

end LongOpt

theorem classify_A (hr : 0 < r) (hd : 80*r ≤ 2*t-r) (T : Set Pt) :
    Local T ∧ DoublyPeriodic T ∧ Covers t r T ∧ density T=delta t r ↔ Orbit T (Test.shape₁ t r) := by
  refine ⟨fun ⟨hl,hp,hc,he⟩ => (show LongOpt t r T from ⟨hr,hd,hl,hc,hp,he⟩).tilted,?_⟩
  intro h
  obtain ⟨hs,hc,he⟩ := Orbit.success (U:=(2*t-r,r/2)) (V:=(-(r/2),2*t-r)) h
    (by rw [det_basis,Test.area₁]; exact (Test.first_pos hr t).ne') (Test.first_patch hr (by linarith))
  rw [det_basis,Test.area₁,abs_of_pos (Test.first_pos hr t)] at he
  exact ⟨hs.local_finite,hs.periodic,hc,he.trans (exact_A hr hd).symm⟩

theorem periodic_A (hr : 0 < r) (hd : 80*r ≤ 2*t-r) (hl : Local T) (hp : DoublyPeriodic T)
    (hc : Covers t r T) (he : density T=delta t r) : Single T := by
  have h := (classify_A hr hd T).mp ⟨hl,hp,hc,he⟩
  exact (Orbit.success (U:=(2*t-r,r/2)) (V:=(-(r/2),2*t-r)) h
    (by rw [det_basis,Test.area₁]; exact (Test.first_pos hr t).ne') (Test.first_patch hr (by linarith))).1

end Broadcast.Plane
end
