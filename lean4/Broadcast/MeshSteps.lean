import Broadcast.NearWidths
import Broadcast.NetRigidity
/-! Return each sampled incident pair to the base tower by an
actual period of the original real broadcast. -/
open Filter Topology Finset
noncomputable section
namespace Broadcast.Plane
open Long
variable {T : Set Pt} {t r L b : ℝ} {a : Params} {x : P} {f : Frame} {S Z : Finset Pt}

theorem step_error {u y : ℤ} {X Y : ℝ} {i : Bool} (hL : 0<L) (hf : Fine r b L)
    (hx : |(u:ℝ)-L*X| ≤ 4) (hy : |(y:ℝ)-L*Y| ≤ 2*(L*b))
    (hu : |orient i u-y| ≤ 11) : |X-orient i Y| ≤ 3*b := by
  have hs := Int.cast_le (R:=ℝ) |>.mpr hu
  apply le_of_mul_le_mul_left _ hL
  rw [← abs_of_pos hL,← abs_mul,abs_of_pos hL]
  rw [abs_le] at hx hy ⊢
  cases i <;> simp [orient,abs_le] at hs ⊢ <;> constructor <;> linarith only [hs,hx,hy,hf.large]

theorem flip_error {u : ℤ} (s : Bool) (h : |(u:ℝ)-L*r/2| ≤ 2*(L*b)) :
    |((orient s u:ℤ):ℝ)-L*orient s (r/2)| ≤ 2*(L*b) ∧
    |((-orient s u:ℤ):ℝ)-L*(-orient s (r/2))| ≤ 2*(L*b) := by
  cases s <;> simp [orient,abs_le] at h ⊢ <;> repeat' apply And.intro
  all_goals linarith only [h]

theorem back_step {p u z : Pt} {i : Bool} {A B : ℝ}
    (ha : |((uv u).1-(uv z).1)-orient i A| ≤ 3*b)
    (hb : |((uv u).2-(uv z).2)-orient i B| ≤ 3*b) :
    boxDist (uv (u+ -(z-p))) (uv p+orient i (A,B)) ≤ 3*b := by
  rw [boxDist_le,map_add,map_neg,map_sub]
  rw [abs_le] at ha hb
  cases i <;> simp [orient] at ha hb ⊢ <;> repeat' apply And.intro
  all_goals linarith only [ha,hb]

def close_to (T : Set Pt) (p : Pt) (ε : ℝ) := ∃ u ∈ T, boxDist (uv u) p ≤ ε

theorem incident_mesh {p : Pt} {i j : Bool} (hs : Scale t r L a) (hf : Fine r b L)
    {B : ℝ} (hz : Patch T p B S Z)
    {z : Pt} (h₀ : z ∈ Z) (h : a.At (S.image (mesh L)) x f)
    (he : a.Edges (S.image (mesh L)) (mesh L z) (i,j) (a.width f) (a.height f) 11)
    (hd : (a.defect (S.image (mesh L)) f:ℝ) < b^2*L^2) :
    ∃ s, close_to T (uv p+orient i (2*t-r,orient s (r/2))) (3*b) ∧
        close_to T (uv p+orient j (-orient s (r/2),2*t-r)) (3*b) := by
  obtain ⟨u,hu,v,hv,s,h₁,h₂,h₃,h₄⟩ := he
  obtain ⟨u,hut,rfl⟩ := mem_image.mp hu
  obtain ⟨v,hvt,rfl⟩ := mem_image.mp hv
  have hu' := ((hz.period _ h₀).neg u).mpr (hz.towers _ hut)
  have hv' := ((hz.period _ h₀).neg v).mpr (hz.towers _ hvt)
  have hD : |(a.D:ℝ)-L*(2*t-r)| ≤ 2*(L*b) := abs_le.mpr
    ⟨by linarith only [hs.lower,hf.large],by linarith only [hs.upper,hf.large]⟩
  obtain ⟨hw,hz'⟩ := hs.near_widths hf h hd
  have hu₁ := mesh_error L u z
  have hv₁ := mesh_error L v z
  refine ⟨s,⟨_,hu',back_step (step_error hs.pos hf ?_ hD h₁)
    (step_error hs.pos hf ?_ (flip_error s hz').1 h₂)⟩,⟨_,hv',
    back_step (step_error hs.pos hf ?_ (flip_error s hw).2 (by rw [sub_neg_eq_add]; exact h₃))
      (step_error hs.pos hf ?_ hD h₄)⟩⟩
  · rw [Int.cast_sub]; exact hu₁.1
  · rw [Int.cast_sub]; exact hu₁.2
  · rw [Int.cast_sub]; exact hv₁.1
  · rw [Int.cast_sub]; exact hv₁.2

theorem LongOpt.near (h : LongOpt t r T) {p : Pt} (hp : p ∈ T) (i j : Bool)
    (hb : 0 < b) (hr : 8*b ≤ r) :
    ∃ s, close_to T (uv p+orient i (2*t-r,orient s (r/2))) (3*b) ∧
        close_to T (uv p+orient j (-orient s (r/2),2*t-r)) (3*b) := by
  obtain ⟨S,Z,hz,hw⟩ := h.mesh_copies hp le_rfl (show 0<b^2 by positivity)
  obtain ⟨L,⟨a,V,hs,_,hsl⟩,hf⟩ := (hw.and (fine_mesh hb hr)).exists
  obtain ⟨q,hq,f,x,hx,hm,he,hd⟩ := hsl.corner (i,j) (hs.enough hf)
  have ha := hx.edges hm (h.approx hz.towers hs f) (by decide) le_rfl
  rw [he] at ha
  obtain ⟨z,hzt,rfl⟩ := mem_image.mp hq
  exact incident_mesh hs hf hz hzt hx ha hd

end Broadcast.Plane
end
