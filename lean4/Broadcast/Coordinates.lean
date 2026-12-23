import Broadcast.Indices
import Broadcast.LongGrid
import Broadcast.Reduction
/-! A reduced integral checkerboard basis. The change of coordinates
is invertible on its stated domain, with determinant factor two. -/
open Finset
noncomputable section
namespace Broadcast.Grid
open Plane

def unturn (u v : ℤ) : Pt := ((u+v)/2,(u-v)/2)
theorem untwist (u v : ℤ) (h : u%2=v%2) : twist (unturn u v) = (u,v) := by
  ext <;> simp [twist,unturn] <;> omega

theorem uv_twist (x : Pt) : uv (embed x) = embed (twist x) := by simp [uv_apply,embed,twist]
theorem embedded (u v : ℤ) (h : u%2=v%2) : embed (unturn u v) = xy (u,v) := by
  apply uv_inj
  rw [uv_twist,untwist _ _ h,uv_xy]
  rfl

namespace Index

def U (p q : ℤ) := unturn p q
def V (z w : ℤ) := unturn (-z) w
def H (p q z w : ℤ) := p*w+q*z
def form (p q z w : ℤ) := coset 0 (U p q) (V z w)

structure Parity (p q z w : ℤ) : Prop where
  hpq : p%2=q%2
  hzw : z%2=w%2

structure Normal (p q z w : ℤ) : Prop extends Parity p q z w where
  hp : 0 < p
  hq : 0 ≤ q
  hz : 0 ≤ z
  le : q ≤ p
  lt : z < p
  hw : p ≤ w

variable {p q z w : ℤ} {t r : ℕ}
namespace Parity
variable (h : Parity p q z w)
include h

theorem left : twist (U p q) = (p,q) := untwist p q h.hpq
theorem right : twist (V z w) = (-z,w) := untwist (-z) w (by have := h.hzw; omega)
theorem map_U : embed (U p q) = xy (p,q) := embedded _ _ h.hpq
theorem map_V : embed (V z w) = xy (-z,w) := by
  rw [V,embedded _ _ (by have := h.hzw; omega),Int.cast_neg]
theorem det_eq : 2*Grid.det (U p q) (V z w) = -H p q z w := by
  have he := h.left
  have hf := h.right
  unfold twist at he hf
  obtain ⟨a,b⟩ := Prod.mk.inj he
  obtain ⟨c,d⟩ := Prod.mk.inj hf
  unfold Grid.det H
  generalize U p q = x at a b ⊢
  generalize V z w = y at c d ⊢
  rw [← a,← b,← d,show z= -(y.1+y.2) by omega]; ring

theorem even : H p q z w%2 = 0 := by have := h.det_eq; omega

theorem single (hd : H p q z w ≠ 0) : Single (form p q z w) :=
  ⟨_,_,_,by have := h.det_eq; omega,rfl⟩

theorem density_eq (hd : 0 < H p q z w) : density (form p q z w) = 2/(H p q z w:ℝ) := by
  have he : 2*(Grid.det (U p q) (V z w):ℝ) = -(H p q z w:ℝ) := by exact_mod_cast h.det_eq
  have hh : (0:ℝ) < H p q z w := by exact_mod_cast hd
  rw [form,coset_density (by have := h.det_eq; omega),abs_of_neg (by linarith),div_eq_div_iff]
  all_goals linarith

theorem of_served (ha : ∀ x, Served t r (basis p q z w) x) : Covers t r (form p q z w) := by
  have hh := covers_of_served ha
  rw [form,← pull_lattice,h.map_U,h.map_V]
  have he : ∃ x : Grid.Pt, embed x = xy (p,q) := ⟨_,h.map_U⟩
  have hf : ∃ x : Grid.Pt, embed x = xy (-z,w) := ⟨_,h.map_V⟩
  exact covers_pull (integral_lattice he hf) hh

theorem mapped : uv '' (embed '' form p q z w) = basis p q z w := by
  rw [form,embed_coset,show embed 0=0 by simp [embed],shift_zero,h.map_U,h.map_V]
  ext x
  rw [Set.mem_image]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨u,by dsimp only; rw [← xy_mat,uv_xy]⟩
  · rintro ⟨u,rfl⟩
    exact ⟨_,⟨u,rfl⟩,by dsimp only; rw [← xy_mat,uv_xy]⟩

end Parity

theorem Normal.pos (h : Normal p q z w) : 0 < H p q z w :=
  add_pos_of_pos_of_nonneg (mul_pos h.hp (h.hp.trans_le h.hw)) (mul_nonneg h.hq h.hz)

theorem twist_det (u v : Grid.Pt) :
    Plane.det (uv (embed u)) (uv (embed v)) = -2*(Grid.det u v:ℝ) := by
  simp [Plane.det,uv_apply,embed,Grid.det]; ring

theorem grid_map (u v : Grid.Pt) :
    uv '' (embed '' coset 0 u v) = lattice (uv (embed u)) (uv (embed v)) := by
  have he (i : Pt) : uv (mat (embed u) (embed v) (embed i)) =
      mat (uv (embed u)) (uv (embed v)) (embed i) := by
    ext <;> simp [uv_apply,mat_apply] <;> ring
  rw [embed_coset,show embed 0=0 by simp [embed],shift_zero]
  ext x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨i,(he i).symm⟩
  · rintro ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,he i⟩

end Index
end Broadcast.Grid
end
