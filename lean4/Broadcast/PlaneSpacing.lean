import Broadcast.MeshSlack
import Broadcast.CornerSteps
/-! A recurrent pair closer than D would lose a fixed positive
amount per copy even after division by the squared mesh factor. -/
open Filter Topology Finset
noncomputable section
namespace Broadcast.Plane
open Long
variable {L t r : ℝ} {T : Set Pt} {a : Params}

theorem mesh_error (L : ℝ) (p q : Pt) :
    |(((mesh L p).1:ℝ)-(mesh L q).1) - L*((uv p).1-(uv q).1)| ≤ 4 ∧
    |(((mesh L p).2:ℝ)-(mesh L q).2) - L*((uv p).2-(uv q).2)| ≤ 4 := by
  simp only [mesh,Grid.twist,pixel,uv_apply,Int.cast_add,Int.cast_sub,abs_le]
  repeat' apply And.intro
  all_goals linarith only [Int.floor_le (L*p.1),Int.lt_floor_add_one (L*p.1),
    Int.floor_le (L*p.2),Int.lt_floor_add_one (L*p.2),
    Int.floor_le (L*q.1),Int.lt_floor_add_one (L*q.1),
    Int.floor_le (L*q.2),Int.lt_floor_add_one (L*q.2)]

def gap (u v : P) := max |u.1-v.1| |u.2-v.2|

theorem mesh_dist (hL : 0 < L) (p q : Pt) :
    |(gap (mesh L p) (mesh L q):ℝ)-L*dist p q| ≤ 4 := by
  have stab {u v : ℝ} (he : |u-L*v| ≤ 4) : |u| ≤ L*|v|+4 ∧ L*|v| ≤ |u|+4 := by
    rw [← abs_of_pos hL,← abs_mul]
    have h := abs_le.mp ((abs_abs_sub_abs_le_abs_sub u (L*v)).trans he)
    constructor <;> linarith only [h]
  obtain ⟨hx,hy⟩ := mesh_error L p q
  obtain ⟨ha,hb⟩ := stab hx
  obtain ⟨hc,hd⟩ := stab hy
  rw [← dist_uv,gap,boxDist,mul_max_of_nonneg _ _ hL.le,abs_le,Int.cast_max,
    Int.cast_abs,Int.cast_abs,Int.cast_sub,Int.cast_sub]
  constructor
  · rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,sub_neg_eq_add,max_le_iff]
    exact ⟨hb.trans (by gcongr; exact le_max_left ..),hd.trans (by gcongr; exact le_max_right ..)⟩
  · rw [sub_le_iff_le_add,add_comm,max_le_iff]
    exact ⟨ha.trans (by gcongr; exact le_max_left ..),hc.trans (by gcongr; exact le_max_right ..)⟩

theorem small_overlap {S : Finset P} {x y : P} (hy : y ∈ S) (hne : x ≠ y)
    {e : ℝ} (he : 0 < e) (hh : 2*e ≤ (a.D:ℝ)-gap x y) :
    4*e^2-1 ≤ (a.loss S x:ℝ) := by
  have hi : gap x y < a.D := by
    exact_mod_cast (show (gap x y:ℝ) < a.D by linarith)
  unfold gap at hi hh
  rw [max_lt_iff] at hi
  rw [Int.cast_max] at hh
  have hu := Int.cast_le (R:=ℝ) |>.mpr (a.overlap hy hne hi.1.le hi.2.le)
  rw [Int.cast_sub,Int.cast_mul,Int.cast_sub,Int.cast_sub,Int.cast_one] at hu
  have hh₁ := sub_le_sub_left (le_max_left (↑|x.1-y.1|:ℝ) (↑|x.2-y.2|:ℝ)) (a.D:ℝ)
  have hh₂ := sub_le_sub_left (le_max_right (↑|x.1-y.1|:ℝ) (↑|x.2-y.2|:ℝ)) (a.D:ℝ)
  linarith only [hu,mul_le_mul (hh.trans hh₁) (hh.trans hh₂) (by positivity) (by linarith)]

namespace LongOpt
variable (h : LongOpt t r T)
include h

theorem apart {p q : Pt} (hp : p ∈ T) (hq : q ∈ T) (hne : p ≠ q) : 2*t-r ≤ dist p q := by
  by_contra! hs
  let b := (2*t-r-dist p q)/4
  have hb : 0<b := by unfold b; linarith
  obtain ⟨S,Z,hz,hw⟩ := h.mesh_copies hp (show 0≤dist p q by unfold dist; positivity)
    (show 0<b^2 by positivity)
  have hm : Tendsto (fun L : ℝ => L*b) atTop atTop := tendsto_id.atTop_mul_const hb
  obtain ⟨L,⟨a,V,hs,hi,hsl⟩,hL⟩ := (hw.and (hm.eventually (eventually_ge_atTop 2))).exists
  obtain ⟨x,hx,hl⟩ := hsl.sparse
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hx
  have hy := hz.copy z hz' q hq le_rfl
  have hxy : mesh L z ≠ mesh L (q+(z-p)) := by
    intro he
    have hh := hi (hz.sub hz') hy he
    exact hne (add_right_cancel (by simpa using hh : p+(z-p)=q+(z-p)))
  have hd := (abs_le.mp (mesh_dist hs.pos z (q+(z-p)))).2
  have he : dist z (q+(z-p)) = dist p q := by
    simp only [dist,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
    rw [show z.1-(q.1+(z.1-p.1))=p.1-q.1 by ring, show z.2-(q.2+(z.2-p.2))=p.2-q.2 by ring]
  rw [he] at hd
  have hu := small_overlap (a:=a) (mem_image_of_mem _ hy) hxy (mul_pos hs.pos hb)
    (by unfold b at hL ⊢; linarith only [hs.lower,hL,hd])
  nlinarith only [hu,hL,hl,show 4 ≤ (L*b)^2 by nlinarith]

theorem approx {S : Finset Pt} (hS : ∀ q ∈ S, q ∈ T) (hs : Scale t r L a)
    (f : Frame) : a.Approx (S.image (mesh L)) f 11 := by
  right
  intro x hx y hy hn
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  have hd := mul_le_mul_of_nonneg_left (h.apart (hS p hp) (hS q hq) (fun he => hn (by rw [he]))) hs.pos.le
  change a.D-11 ≤ gap _ _
  apply (Int.cast_le (R:=ℝ)).mp
  rw [Int.cast_sub,Int.cast_ofNat]
  linarith only [(abs_le.mp (mesh_dist hs.pos p q)).1,hs.upper,hd]

end LongOpt
end Broadcast.Plane
end
