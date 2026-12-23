import Broadcast.Standard
/-! Either of the two projection steps can be primitive. The step
condition is applied to the original coordinates, not to the uv grid. -/
noncomputable section
namespace Broadcast.Grid.Index
variable {t r : ℕ} {p q z w : ℤ} {T : Set Pt}

def Eligible (p q z w : ℤ) :=
  Int.gcd ((p-q)/2) ((w+z)/2) = 1 ∨ Int.gcd ((p+q)/2) ((w-z)/2) = 1
instance (p q z w : ℤ) : Decidable (Eligible p q z w) := by unfold Eligible; infer_instance

theorem eligible_iff (hp : Parity p q z w) :
    Eligible p q z w ↔ Int.gcd (U p q).2 (V z w).2=1 ∨ Int.gcd (U p q).1 (V z w).1=1 := by
  have hw : (-z-w)/2 = -((w+z)/2) := by have := hp.hzw; omega
  unfold Eligible U V unturn
  dsimp
  rw [show -z+w=w-z by omega]
  rw [hw,Int.gcd_neg]

theorem projected (hp : Parity p q z w) (hs : Standard T) (s : Plane.Motion) (he : form p q z w = motion s '' T) :
    Eligible p q z w := by
  rw [eligible_iff hp,← projection_iff,← xprojection_iff,← form,he]
  obtain ⟨l,a,_,rfl⟩ := hs
  have h₁ : motion s (a,1) ∈ motion s '' cyclic l a {0} :=
    Set.mem_image_of_mem _ (congruence.mpr (by simp))
  have h₂ : motion s (-a,-1) ∈ motion s '' cyclic l a {0} :=
    Set.mem_image_of_mem _ (congruence.mpr (by simp))
  rcases s with ⟨_|_,_|_,_|_⟩ <;>
    first | exact .inl ⟨_,h₁,rfl⟩ | exact .inl ⟨_,h₂,rfl⟩ |
            exact .inr ⟨_,h₁,rfl⟩ | exact .inr ⟨_,h₂,rfl⟩

theorem realizer (hp : Parity p q z w) (hh : 0 < H p q z w) (he : Eligible p q z w)
    (hc : Covers t r (form p q z w)) :
    ∃ T, Standard T ∧ Covers t r T ∧ density T = 2/(H p q z w:ℝ) := by
  have hd : det (U p q) (V z w) ≠ 0 := by have := hp.det_eq; omega
  rcases (eligible_iff hp).mp he with hx|hx
  · exact ⟨_,standard_from hd hx,hc,hp.density_eq hh⟩
  let s : Plane.Motion := ⟨true,false,false⟩
  have hd' : det (motion s (U p q)) (motion s (V z w)) ≠ 0 := by
    rw [show det (motion s (U p q)) (motion s (V z w)) = -det (U p q) (V z w) by
      simp [det,s,motion,intFlip]]
    exact neg_ne_zero.mpr hd
  obtain ⟨_,hc',hm⟩ := move_full 0 s hd hc
  exact ⟨_,by rw [moved]; exact standard_from hd' hx,hc',hm.trans (hp.density_eq hh)⟩

theorem standard_reduce (h : Range t r) (hs : Standard T) (hc : Covers t r T) :
    ∃ p q z w, Case t r p q z w ∧ Eligible p q z w ∧ density T=2/(H p q z w:ℝ) := by
  obtain ⟨u,v,hd,rfl,_⟩ := standard_lattice hs
  obtain ⟨s,p,q,z,w,hn,he,hc',_,hh⟩ := normalize_cover hd hc
  exact ⟨p,q,z,w,⟨h,hn,hc'⟩,projected hn.toParity hs s he,hh⟩

end Broadcast.Grid.Index
end
