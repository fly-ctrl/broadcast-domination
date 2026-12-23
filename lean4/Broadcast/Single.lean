import Broadcast.Switch
import Broadcast.Translate
/-! The single-lattice class includes all real generators of nonzero
determinant and all real translations. -/
open Set
open scoped ENNReal
noncomputable section
namespace Broadcast.Plane

def Single (T : Set Pt) := ∃ p U V, det U V ≠ 0 ∧ T = shift p (lattice U V)
def deltaLat (t r : ℝ) : ℝ≥0∞ := sInf {d | ∃ T, Single T ∧ Covers t r T ∧ density T = d}
def Orbit (T L : Set Pt) := ∃ p : Pt, ∃ s : Motion, T = shift p (xy '' (s.act '' L))

variable {T L : Set Pt} {U V : Pt} {t r : ℝ}

theorem Single.local_finite (h : Single T) : Local T := by
  obtain ⟨p,U,V,hd,rfl⟩ := h
  exact (lattice_local hd).shifted p

theorem Orbit.original (h : Orbit T L) :
    ∃ p : Pt, ∃ s : Motion, T = shift p (s.act '' (xy '' L)) := by
  obtain ⟨p,s,rfl⟩ := h
  obtain ⟨a,ha⟩ := s.cartesian
  exact ⟨p,a,by simp only [image_image,ha]⟩

theorem Orbit.refl (L : Set Pt) : Orbit (xy '' L) L :=
  ⟨0,Motion.ident,by rw [shift_zero,show Motion.ident.act = id from rfl,Set.image_id]⟩

theorem xy_ne (hd : det U V ≠ 0) : det (xy U) (xy V) ≠ 0 := by
  rw [xy_det]; exact div_ne_zero (neg_ne_zero.mpr hd) (by norm_num)

theorem single_iff : Single T ↔ ∃ p U V, det U V ≠ 0 ∧ T = shift p (xy '' lattice U V) := by
  constructor
  · rintro ⟨p,A,B,hd,rfl⟩
    refine ⟨p,uv A,uv B,?_,by rw [xy_image,xy_uv,xy_uv]⟩
    intro he
    apply hd
    have hh := xy_det (uv A) (uv B)
    rwa [xy_uv,xy_uv,he,neg_zero,zero_div] at hh
  · rintro ⟨p,U,V,hd,rfl⟩
    exact ⟨p,_,_,xy_ne hd,by rw [xy_image]⟩

theorem transformed_density (hd : det U V ≠ 0) (p : Pt) :
    density (shift p (xy '' lattice U V)) = ENNReal.ofReal (2/|det U V|) := by
  rw [xy_image,shift_density _ (xy_ne hd),xy_det,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
    div_div_eq_mul_div,one_mul]

theorem Orbit.success (h : Orbit T (lattice U V)) (hd : det U V ≠ 0)
    (hc : ∀ x, Served t r (lattice U V) x) :
    Single T ∧ Covers t r T ∧ density T = ENNReal.ofReal (2/|det U V|) := by
  obtain ⟨p,s,rfl⟩ := h
  have he := s.det_eq U V
  have hd' := abs_pos.mp ((abs_pos.mpr hd).trans_eq he.symm)
  refine ⟨single_iff.mpr ⟨p,_,_,hd',by rw [s.lattice_eq]⟩,
    covers_shift.mpr (image_covers.mpr (s.served hc)),?_⟩
  rw [s.lattice_eq,transformed_density hd',he]

namespace Test
def Matches (t r : ℝ) (T : Set Pt) :=
  (second t r ≤ first t r ∧ Orbit T (shape₁ t r)) ∨
  (first t r ≤ second t r ∧ Orbit T (shape₂ t r))

theorem Matches.enough (hr : 0 < r) (ht : r ≤ t) (hm : Matches t r T) :
    Single T ∧ Covers t r T ∧ density T = ENNReal.ofReal (2 / goal t r) := by
  rcases hm with ⟨he,h⟩|⟨he,h⟩
  · have hu := Orbit.success (U:=(2*t-r,r/2)) (V:=(-(r/2),2*t-r)) h
      (by rw [det_basis,area₁]; exact (first_pos hr t).ne') (first_patch hr ht)
    rw [det_basis,area₁,abs_of_pos (first_pos hr t)] at hu
    rwa [goal,max_eq_left he]
  · have hu := Orbit.success (U:=(5*(4*t-r)/16,2*(4*t-r)/16))
      (V:=(-(3*(4*t-r)/16),6*(4*t-r)/16)) h
      (by rw [det_basis,area₂]; exact (second_pos hr ht).ne') (second_patch hr ht he)
    rw [det_basis,area₂,abs_of_pos (second_pos hr ht)] at hu
    rwa [goal,max_eq_right he]

theorem equality_case (hr : 0 < r) (ht : r ≤ t) (hs : Single T) (hc : Covers t r T)
    (he : density T = ENNReal.ofReal (2 / goal t r)) : Matches t r T := by
  obtain ⟨p,U,V,hd,rfl⟩ := single_iff.mp hs
  rw [transformed_density hd] at he
  have hg := goal_pos hr t
  have hu := abs_pos.mpr hd
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity),div_eq_div_iff hu.ne' hg.ne'] at he
  have hh : goal t r = |det U V| := by linarith
  obtain ⟨s,h⟩ := rigid hd hr ht (image_covers.mp (covers_shift.mp hc)) hh.le
  have hv : Orbit (shift p (xy '' lattice U V)) (s.act '' lattice U V) :=
    ⟨p,s.inv,by rw [Set.image_image s.inv.act s.act]; simp only [Motion.inv_act,Set.image_id']⟩
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact .inl ⟨(le_max_right ..).trans_eq (hh.trans h₂),h₁ ▸ hv⟩
  · exact .inr ⟨(le_max_left ..).trans_eq (hh.trans h₂),h₁ ▸ hv⟩

theorem value (hr : 0 < r) (ht : r ≤ t) :
    deltaLat t r = ENNReal.ofReal (2/goal t r) := by
  apply le_antisymm
  · apply sInf_le
    rcases le_total (first t r) (second t r) with h|h
    · exact ⟨_,Matches.enough hr ht (.inr ⟨h,Orbit.refl _⟩)⟩
    · exact ⟨_,Matches.enough hr ht (.inl ⟨h,Orbit.refl _⟩)⟩
  · apply le_sInf
    rintro d ⟨T,hs,hc,rfl⟩
    obtain ⟨p,U,V,hd,rfl⟩ := single_iff.mp hs
    rw [transformed_density hd]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by norm_num) (abs_pos.mpr hd)
      (bound hd hr ht (image_covers.mp (covers_shift.mp hc))))

end Test
end Broadcast.Plane
end
