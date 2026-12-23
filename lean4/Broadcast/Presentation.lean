import Broadcast.Pair

/-! Explicit reindexing of a two-class motif. No counting with
multiplicity, even in the nonlattice cases. -/
open Finset
noncomputable section
namespace Broadcast.Plane
variable {L : Pt →ₗ[ℝ] Pt} {P Q V : Pt} {M : Motif} {a t r : ℝ}

structure Presents (L : Pt →ₗ[ℝ] Pt) (M : Motif) (P Q V : Pt) : Prop where
  period₁ : L (vec M.A M.B 3 1) = P
  period₂ : L (M.A+M.B) = Q
  offset : L (vec M.A M.B 2 1+M.D) = V

theorem vec_smul (A B : Pt) (i j : ℤ) : vec A B i j = i • A + j • B := by
  ext <;> simp [vec,zsmul_eq_mul,mul_comm]

theorem map_vec (L : Pt →ₗ[ℝ] Pt) (A B : Pt) (i j : ℤ) :
    L (vec A B i j) = vec (L A) (L B) i j := by simp only [vec_smul,map_add,map_zsmul]

namespace Presents
variable (h : Presents L M P Q V)
include h

theorem even_loc (k l : ℤ) : L (M.loc (3*k+l,k+l)) = vec P Q k l := by
  rw [Motif.loc_eq,if_neg (show ¬oddIndex (3*k+l,k+l) by unfold oddIndex; dsimp; omega),add_zero]
  rw [← h.period₁,← h.period₂,← map_vec]
  apply congrArg L
  ext <;> simp [Motif.base,vec] <;> ring

theorem odd_loc (k l : ℤ) : L (M.loc (3*k+l+2,k+l+1)) = V + vec P Q k l := by
  rw [Motif.loc_eq,if_pos (show oddIndex (3*k+l+2,k+l+1) by unfold oddIndex; dsimp; omega)]
  rw [← h.period₁,← h.period₂,← h.offset,← map_vec,← map_add]
  apply congrArg L
  ext <;> simp [Motif.base,vec] <;> ring

theorem part (i : Grid.Pt) :
    (¬oddIndex i ∧ L (M.loc i) ∈ lattice P Q) ∨ (oddIndex i ∧ L (M.loc i) ∈ shift V (lattice P Q)) := by
  obtain ⟨i,j⟩ := i
  by_cases hh : oddIndex (i,j)
  · right
    refine ⟨hh,?_⟩
    unfold oddIndex at hh
    dsimp only at hh
    let k := (i-j-1)/2
    let l := j-k-1
    have e : (i,j) = (3*k+l+2,k+l+1) := by ext <;> dsimp [k,l] <;> omega
    rw [e,h.odd_loc]
    exact ⟨_,vec_mem ..,rfl⟩
  · left
    refine ⟨hh,?_⟩
    unfold oddIndex at hh
    dsimp only at hh
    let k := (i-j)/2
    let l := j-k
    have e : (i,j) = (3*k+l,k+l) := by ext <;> dsimp [k,l] <;> omega
    rw [e,h.even_loc]
    exact vec_mem ..

theorem image : L '' M.towers = pair P Q V := by
  ext x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact (h.part i).imp And.right And.right
  · rintro (hx|⟨x,hx,rfl⟩)
    · obtain ⟨i,j,rfl⟩ := mem_vec.mp hx
      exact ⟨_,⟨_,rfl⟩,h.even_loc i j⟩
    · obtain ⟨i,j,rfl⟩ := mem_vec.mp hx
      exact ⟨_,⟨_,rfl⟩,h.odd_loc i j⟩

theorem inj (hd : det M.A M.B ≠ 0) (ha : Apart P Q V) : Function.Injective M.loc := by
  intro i j he
  have hu : oddIndex i ↔ oddIndex j := by
    rcases h.part i with ⟨hi,hi'⟩|⟨hi,hi'⟩ <;>
      rcases h.part j with ⟨hj,hj'⟩|⟨hj,hj'⟩
    · simp [hi,hj]
    · rw [he] at hi'
      exact (Set.disjoint_left.mp ha.disjoint hi' hj').elim
    · rw [he] at hi'
      exact (Set.disjoint_left.mp ha.disjoint hj' hi').elim
    · simp [hi,hj]
  rw [Motif.loc_eq,Motif.loc_eq,hu] at he
  exact M.base_inj hd (add_right_cancel he)

end Presents

structure ScaleMap (L : Pt →ₗ[ℝ] Pt) (a : ℝ) : Prop where
  pos : 0 < a
  bij : Function.Bijective L
  dist_eq : ∀ p q, a * dist (L p) (L q) = boxDist p q

theorem transport {T : Set Pt} (h : ScaleMap L a)
    (hc : ∀ x, Served (a*t) (a*r) T x) : Covers t r (L '' T) := by
  classical
  intro x
  obtain ⟨u,rfl⟩ := h.bij.2 x
  obtain ⟨s,hs,he⟩ := hc u
  refine ⟨s.image L,?_,?_⟩
  · intro _ hv
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hv
    exact Set.mem_image_of_mem _ (hs _ hv')
  rw [sum_image h.bij.1.injOn]
  apply le_of_mul_le_mul_left _ h.pos
  rw [mul_sum]
  refine he.trans_eq (sum_congr rfl fun y _ => ?_)
  rw [power,mul_max_of_nonneg _ _ h.pos.le,mul_sub,h.dist_eq,mul_zero]

def half : Pt →ₗ[ℝ] Pt := (1/2:ℝ) • xy

theorem half_apply (p : Pt) : half p = ((p.1+p.2)/4,(p.1-p.2)/4) := by
  ext <;> simp [half,xy_apply] <;> ring

theorem half_scale : ScaleMap half 2 := by
  refine ⟨by norm_num,⟨?_,?_⟩,?_⟩
  · intro x y h
    rw [half_apply,half_apply,Prod.mk.injEq] at h
    ext <;> linarith
  · rintro ⟨x,y⟩
    exact ⟨(2*(x+y),2*(x-y)),by ext <;> simp [half_apply] <;> ring⟩
  · intro p q
    have he : dist (xy p) (xy q) = boxDist p q := by rw [← dist_uv,uv_xy,uv_xy]
    rw [← he,dist,dist]
    simp only [half,LinearMap.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    ring

theorem xy_scale : ScaleMap xy 1 :=
  ⟨one_pos,⟨xy_inj,fun p => ⟨_,xy_uv p⟩⟩,fun p q => by rw [one_mul,← dist_uv,uv_xy,uv_xy]⟩

end Broadcast.Plane
end
