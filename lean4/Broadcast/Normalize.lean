import Broadcast.Coordinates
/-! All changes of basis preserve the original grid. We keep the
isometry and translation in the conclusion for the projection criterion. -/
open Finset
noncomputable section
namespace Broadcast.Grid
open Plane

def intFlip (b : Bool) (n : ℤ) := if b then -n else n
def motion (s : Motion) (x : Pt) : Pt :=
  if s.swap then (intFlip s.sx x.2,intFlip s.sy x.1) else (intFlip s.sx x.1,intFlip s.sy x.2)

theorem embed_motion (s : Motion) (x : Pt) : embed (motion s x) = s.act (embed x) := by
  rcases s with ⟨_|_,_|_,_|_⟩ <;> simp [motion,intFlip,sign,Motion.act,embed]

theorem motion_inj (s : Motion) : Function.Injective (motion s) := by
  intro x y h
  apply embed_injective
  apply s.inj
  rw [← embed_motion,← embed_motion,h]

theorem motion_covers {T : Set Pt} {t r : ℕ} (h : Covers t r T) (s : Motion) :
    Covers t r (motion s '' T) := by
  intro x
  have he : motion s (motion s.inv x) = x := by
    apply embed_injective; simp [embed_motion]
  obtain ⟨a,ha,hh⟩ := h (motion s.inv x)
  refine ⟨a.image (motion s),?_,?_⟩
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact Set.mem_image_of_mem _ (ha v hv)
  · rw [sum_image (motion_inj _).injOn]
    refine hh.trans_eq (sum_congr rfl fun z _ => ?_)
    conv_rhs => lhs; rw [← he]
    generalize motion s.inv x = y
    rcases s with ⟨_|_,_|_,_|_⟩ <;> simp [power,dist,motion,intFlip] <;> omega

theorem unshift_coset {a u v : Pt} {t r : ℕ} (h : Covers t r (coset a u v)) :
    Covers t r (coset 0 u v) := by
  have he : place (-a) true (coset a u v) = coset 0 u v := by
    ext q
    simp [place,reflect,mem_coset]
    apply exists_congr; intro i; apply exists_congr; intro j
    rw [add_assoc,add_comm a,add_left_inj]
  rw [← he]
  exact place_covers h (-a) true

namespace Index
variable {a u v : Grid.Pt} {t r : ℕ}

theorem integral_normal (s : Motion) {p q z w : ℝ}
    (hn : Reduced p q z w) (he : basis p q z w = uv '' (embed '' (motion s '' coset 0 u v))) :
    ∃ i j k l : ℤ, p = i ∧ q = j ∧ z = k ∧ w = l ∧ Normal i j k l := by
  have ha : (p,q) ∈ basis p q z w := lattice_A ..
  have hb : (-z,w) ∈ basis p q z w := lattice_B ..
  rw [he] at ha hb
  obtain ⟨_,⟨x,_,rfl⟩,hx⟩ := ha
  obtain ⟨_,⟨y,_,rfl⟩,hy⟩ := hb
  rw [uv_twist,embed,Prod.mk.injEq] at hx hy
  have hh : z = (-((twist y).1):ℤ) := by rw [Int.cast_neg,hy.1,neg_neg]
  refine ⟨_,_,_,_,hx.1.symm,hx.2.symm,hh,hy.2.symm,?_⟩
  rw [← hx.1,← hx.2,hh,← hy.2] at hn
  refine ⟨⟨valid_twist x,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · have := valid_twist y; unfold Long.valid at this; omega
  · exact_mod_cast hn.hp
  · exact_mod_cast hn.hq
  · exact_mod_cast hn.hz
  · exact_mod_cast hn.le
  · exact_mod_cast hn.lt
  · exact_mod_cast hn.hw

theorem normalize (hd : Grid.det u v ≠ 0) :
    ∃ (s : Motion) (p q z w : ℤ), Normal p q z w ∧
      form p q z w = motion s '' coset 0 u v ∧ H p q z w = 2*|Grid.det u v| := by
  have hd' : Plane.det (uv (embed u)) (uv (embed v)) ≠ 0 := by
    rw [twist_det]; exact mul_ne_zero (by norm_num) (by exact_mod_cast hd)
  obtain ⟨s,p,q,z,w,hn,he,ha⟩ := reduced hd'
  obtain ⟨o,ho⟩ := s.cartesian
  have hmap (T : Set Grid.Pt) :
      s.act '' (uv '' (embed '' T)) = uv '' (embed '' (motion o '' T)) := by
    simp only [← Set.image_comp]
    apply Set.image_congr
    intro x _
    apply xy_inj
    simp [ho,embed_motion]
  rw [← grid_map,hmap] at he
  obtain ⟨i,j,k,l,rfl,rfl,rfl,rfl,h⟩ := integral_normal o hn he
  refine ⟨o,i,j,k,l,h,?_,?_⟩
  · apply Set.image_injective.mpr embed_injective
    apply Set.image_injective.mpr uv_inj
    exact h.mapped.trans he
  · rw [twist_det,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),area] at ha
    unfold H
    exact_mod_cast ha

theorem normalize_cover (hd : Grid.det u v ≠ 0) (hc : Covers t r (coset a u v)) :
    ∃ (s : Motion) (p q z w : ℤ), Normal p q z w ∧
      form p q z w = motion s '' coset 0 u v ∧ Covers t r (form p q z w) ∧
      H p q z w = 2*|Grid.det u v| ∧ density (coset a u v) = 2/(H p q z w:ℝ) := by
  obtain ⟨s,p,q,z,w,h,he,hh⟩ := normalize hd
  refine ⟨s,_,_,_,_,h,he,by rw [he]; exact motion_covers (unshift_coset hc) s,hh,?_⟩
  rw [coset_density hd,hh]; push_cast
  rw [← div_div,div_self (by norm_num : (2:ℝ) ≠ 0)]

end Index
end Broadcast.Grid
end
