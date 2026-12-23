import Broadcast.ExactG
/-! Standard patterns are the homogeneous congruences of §1.
No arbitrary translate is included in the infimum. -/
noncomputable section
namespace Broadcast.Grid

def Standard (T : Set Pt) : Prop := ∃ (l : ℕ) (h : ℤ), 0 < l ∧ T = cyclic l h {0}
def deltaStandard (t r : ℕ) := sInf {d | ∃ T, Standard T ∧ Covers t r T ∧ density T = d}

variable {t r l : ℕ} {h : ℤ} {u v : Pt} {T : Set Pt}

theorem congruence {x : Pt} : x ∈ cyclic l h {0} ↔ (l:ℤ) ∣ x.1-h*x.2 := by
  simp only [cyclic,res,Set.mem_ofPred_eq,Finset.mem_singleton,Int.dvd_iff_emod_eq_zero]

theorem standard_basis (l : ℕ) (h : ℤ) :
    cyclic l h {0} = coset 0 (l,0) (h,1) := by
  ext x
  rw [congruence]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i,x.2,?_⟩
    ext <;> simp
    linarith
  · rintro ⟨i,j,rfl⟩
    refine ⟨i,?_⟩; simp; ring

theorem standard_lattice (h : Standard T) :
    ∃ u v, det u v ≠ 0 ∧ T = coset 0 u v ∧ ∃ x ∈ T, x.2=1 := by
  obtain ⟨l,a,hl,rfl⟩ := h
  exact ⟨_,_,by simp [det,hl.ne'],standard_basis l a,(a,1),congruence.mpr (by simp),rfl⟩

theorem Standard.single (h : Standard T) : Single T := by
  obtain ⟨u,v,hd,he,_⟩ := standard_lattice h
  exact ⟨0,u,v,hd,he⟩

theorem standard_from (hd : det u v ≠ 0) (he : Int.gcd u.2 v.2 = 1) : Standard (coset 0 u v) := by
  obtain ⟨i,j,hij⟩ := Int.isCoprime_iff_gcd_eq_one.mpr he
  let a := i*u.1+j*v.1
  refine ⟨(det u v).natAbs,a,Int.natAbs_pos.mpr hd,?_⟩
  ext x
  rw [congruence,Int.natAbs_dvd]
  constructor
  · rintro ⟨k,m,rfl⟩
    refine ⟨k*j-m*i,?_⟩
    simp [a,det,zsmul_eq_mul]
    linear_combination -(k*u.1+m*v.1)*hij
  · rintro ⟨k,hk⟩
    refine ⟨x.2*i+k*v.2,x.2*j-k*u.2,?_⟩
    unfold a det at hk
    ext <;> simp [zsmul_eq_mul]
    · linarith only [hk]
    · linear_combination x.2*hij

theorem projection_iff :
    (∃ x ∈ coset 0 u v, x.2=1) ↔ Int.gcd u.2 v.2=1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one]
  constructor
  · rintro ⟨_,⟨i,j,rfl⟩,he⟩
    exact ⟨i,j,by simpa [zsmul_eq_mul] using he⟩
  · rintro ⟨i,j,he⟩
    exact ⟨_,⟨i,j,rfl⟩,by simpa [zsmul_eq_mul] using he⟩

theorem standard_iff (hd : det u v ≠ 0) : Standard (coset 0 u v) ↔ Int.gcd u.2 v.2=1 := by
  constructor
  · intro h; obtain ⟨_,_,_,_,hx⟩ := standard_lattice h; exact projection_iff.mp hx
  · exact standard_from hd

theorem xprojection_iff :
    (∃ x ∈ coset 0 u v, x.1=1) ↔ Int.gcd u.1 v.1=1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one]
  constructor
  · rintro ⟨_,⟨i,j,rfl⟩,he⟩
    exact ⟨i,j,by simpa [zsmul_eq_mul] using he⟩
  · rintro ⟨i,j,he⟩
    exact ⟨_,⟨i,j,rfl⟩,by simpa [zsmul_eq_mul] using he⟩

theorem standard_le (hs : Standard T) (hc : Covers t r T) : deltaStandard t r ≤ density T := by
  apply csInf_le _ (show density T ∈ {d | ∃ U, Standard U ∧ Covers t r U ∧ density U = d}
    from ⟨T,hs,hc,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨T,_,_,rfl⟩; exact density_nonneg _

end Broadcast.Grid
end
