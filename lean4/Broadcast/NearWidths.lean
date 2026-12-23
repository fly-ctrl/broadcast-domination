import Broadcast.PlaneSpacing
/-! Room deficit controls both side lengths quadratically. -/
open Filter Topology Finset
noncomputable section
namespace Broadcast.Plane
open Long
variable {t r L b : ℝ} {a : Params} {x : P} {f : Frame} {S : Finset P}

theorem Scale.allowance (hs : Scale t r L a) :
    (L*r)^2/4-L*r-2 ≤ (a.allowance:ℝ) := by
  have ha : (2:ℝ) ≤ a.r := by exact_mod_cast a.hr
  have hh : (a.r:ℝ) ≤ 2*((a.r/2:ℤ):ℝ)+1 := by exact_mod_cast (show a.r≤2*(a.r/2)+1 by omega)
  have hg := pow_le_pow_left₀ (show 0 ≤ L*r-2 by linarith only [ha,hs.rhigh])
    (show L*r-2 ≤ 2*((a.r/2:ℤ):ℝ) by linarith only [hs.rlow,hh]) 2
  have hi : (a.r/2)^2-2 ≤ a.allowance := by
    unfold Params.allowance; have := a.F_sandwich.1; omega
  have hu := Int.cast_le (R:=ℝ) |>.mpr hi
  rw [Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at hu
  linarith only [hg,hu]

structure Fine (r b L : ℝ) : Prop where
  bp : 0 < b
  small : 8*b ≤ r
  error : L*r+3 ≤ (L*b)^2
  large : 22 ≤ L*b

theorem fine_mesh (hb : 0 < b) (hr : 8*b ≤ r) : ∀ᶠ L : ℝ in atTop, Fine r b L := by
  have hm : Tendsto (fun L : ℝ => L*b) atTop atTop := tendsto_id.atTop_mul_const hb
  have hk : Tendsto (fun L : ℝ => L*b^2) atTop atTop :=
    tendsto_id.atTop_mul_const (by positivity)
  filter_upwards [eventually_ge_atTop 1,hm.eventually (eventually_ge_atTop 22),
    hk.eventually (eventually_ge_atTop (r+3))] with L hL hh hg
  exact ⟨hb,hr,by linarith only [hL,mul_le_mul_of_nonneg_left hg (show 0 ≤ L by linarith)],hh⟩

theorem Scale.enough (hs : Scale t r L a) (h : Fine r b L) : b^2*L^2 ≤ (a.allowance:ℝ) := by
  have hh := mul_le_mul_of_nonneg_left h.small hs.pos.le
  have hg := pow_le_pow_left₀ (show 0 ≤ L*(8*b) from by have := h.bp; have := hs.pos; positivity) hh 2
  linarith only [hs.allowance,hg,h.error,sq_nonneg (L*b)]

theorem near_length {w z : ℝ} (hw : 0 ≤ w) (hs : w+z ≤ L*r) (hp : (L*r)^2/4-w*z ≤ 2*(L*b)^2)
    (hh : Fine r b L) : |w-L*r/2| ≤ 2*(L*b) := by
  have hg := mul_le_mul_of_nonneg_left hs hw
  apply (sq_le_sq₀ (abs_nonneg _) (by linarith only [hh.large])).mp
  rw [sq_abs]
  linarith only [hp,hg,sq_nonneg (L*b)]

theorem Scale.near_widths (hs : Scale t r L a) (hf : Fine r b L)
    (h : a.At S x f) (hd : (a.defect S f:ℝ) < b^2*L^2) :
    |(a.width f:ℝ)-L*r/2| ≤ 2*(L*b) ∧ |(a.height f:ℝ)-L*r/2| ≤ 2*(L*b) := by
  have hu : Long.area (a.room f) ≤ a.width f*a.height f+1 := by
    have := h.bounds
    have hh := (rect_estimate
      (show f.w.1+(a.D+1)/2 ≤ f.e.1-a.D/2 by omega)
      (show f.s.2+(a.D+1)/2 ≤ f.n.2-a.D/2 by omega)).2
    rw [show f.e.1-a.D/2-(f.w.1+(a.D+1)/2) = a.width f by unfold Params.width; omega,
      show f.n.2-a.D/2-(f.s.2+(a.D+1)/2) = a.height f by unfold Params.height; omega] at hh
    exact hh
  have ha : a.allowance - 1 - a.defect S f ≤ a.width f*a.height f := by
    have := a.hr
    unfold Params.defect; split <;> omega
  have hh := Int.cast_le (R:=ℝ) |>.mpr ha
  push_cast at hh
  have hp : (L*r)^2/4-(a.width f:ℝ)*a.height f ≤ 2*(L*b)^2 := by
    linarith only [hs.allowance,hf.error,hh,hd]
  obtain ⟨hw,hz,hsize⟩ := h.size
  have hsz : (a.width f:ℝ)+a.height f ≤ L*r :=
    le_trans (by exact_mod_cast hsize) hs.rhigh
  exact ⟨near_length (by exact_mod_cast hw.le) hsz hp hf,
    near_length (by exact_mod_cast hz.le) (by rwa [add_comm]) (by rwa [mul_comm (a.height f:ℝ)]) hf⟩

end Broadcast.Plane
end
