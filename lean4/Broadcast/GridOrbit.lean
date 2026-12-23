import Broadcast.Winners
/-! Return to the original grid coordinates and arbitrary translations. -/
noncomputable section
namespace Broadcast.Grid

variable {t r : ℕ} {p q z w : ℤ} {T : Set Pt} {u v : Pt}

def move (a : Pt) (s : Plane.Motion) (T : Set Pt) : Set Pt :=
  (fun x => a+motion s x) '' T

theorem undoes (a : Pt) (s : Plane.Motion) (u v : Pt) :
    move a s.inv (motion s '' coset 0 u v) = coset a u v := by
  have he (x : Pt) : motion s.inv (motion s x) = x := by
    apply Plane.embed_injective; simp [embed_motion]
  rw [move,Set.image_image]
  simp only [he]
  ext x
  constructor
  · rintro ⟨_,⟨i,j,rfl⟩,rfl⟩
    exact ⟨i,j,by rw [zero_add,add_assoc]⟩
  · rintro ⟨i,j,rfl⟩
    exact ⟨_,⟨i,j,rfl⟩,by rw [zero_add,add_assoc]⟩

theorem moved (a : Pt) (s : Plane.Motion) (u v : Pt) :
    move a s (coset 0 u v) = coset a (motion s u) (motion s v) := by
  have he (i j : ℤ) : motion s (i • u + j • v) = i • motion s u + j • motion s v := by
    rcases s with ⟨_|_,_|_,_|_⟩ <;> ext <;> simp [motion,intFlip,zsmul_eq_mul] <;> ring
  ext x
  constructor
  · rintro ⟨_,⟨i,j,rfl⟩,rfl⟩
    exact ⟨i,j,by simp only [zero_add,he,add_assoc]⟩
  · rintro ⟨i,j,rfl⟩
    exact ⟨_,⟨i,j,rfl⟩,by simp only [zero_add,he,add_assoc]⟩

theorem move_full (a : Pt) (s : Plane.Motion) (hd : det u v ≠ 0)
    (hc : Covers t r (coset 0 u v)) :
    Single (move a s (coset 0 u v)) ∧ Covers t r (move a s (coset 0 u v)) ∧
      density (move a s (coset 0 u v)) = density (coset 0 u v) := by
  have he : |(det (motion s u) (motion s v):ℝ)|=|(det u v:ℝ)| := by
    have hh := s.det_eq (Plane.embed u) (Plane.embed v)
    rw [← embed_motion,← embed_motion] at hh
    simpa [Plane.det,Plane.embed,det,mul_comm] using hh
  have hu : det (motion s u) (motion s v) ≠ 0 := by
    have hh : (0:ℝ) < |(det u v:ℝ)| := abs_pos.mpr (by exact_mod_cast hd)
    rw [← he] at hh
    exact_mod_cast abs_pos.mp hh
  rw [moved]
  refine ⟨⟨_,_,_,hu,rfl⟩,?_,by rw [coset_density hd,coset_density hu,he]⟩
  have hv := motion_covers hc s
  rw [show motion s '' coset 0 u v = coset 0 (motion s u) (motion s v) by
    simpa [move] using moved 0 s u v] at hv
  simpa [coset_placed,reflect] using place_covers hv a true

namespace Index

def Maximal (t r : ℕ) (p q z w : ℤ) :=
  (r=2 ∧ p=D t r ∧ w=D t r ∧ q*z=0) ∨ (3 ≤ r ∧ Listed t r p q z w)

def Orbit (t r : ℕ) (T : Set Pt) :=
  ∃ (a : Pt) (s : Plane.Motion) (p q z w : ℤ), Normal p q z w ∧
    Maximal t r p q z w ∧ T=move a s (form p q z w)

theorem Maximal.correct (h : Maximal t r p q z w) (hr : Range t r) (hn : Normal p q z w) :
    Covers t r (form p q z w) ∧ H p q z w=best t r := by
  rcases h with ⟨rfl,ha,hb,hc⟩|⟨_,he⟩
  · exact ⟨rolled hr hn ha hb hc,by rw [H,ha,hb,hc,two_value hr,sq,add_zero]⟩
  · exact he.correct hr

theorem Orbit.suffices (h : Orbit t r T) (hr : Range t r) :
    Single T ∧ Covers t r T ∧ density T = 2/(best t r:ℝ) := by
  obtain ⟨a,s,p,q,z,w,hn,hm,rfl⟩ := h
  obtain ⟨hc,he⟩ := hm.correct hr hn
  have hd : det (U p q) (V z w) ≠ 0 := by have := hn.pos; have := hn.det_eq; omega
  obtain ⟨hs,hc',hg⟩ := move_full a s hd hc
  exact ⟨hs,hc',hg.trans (by rw [← form,hn.density_eq hn.pos,he])⟩

end Index
end Broadcast.Grid
end
