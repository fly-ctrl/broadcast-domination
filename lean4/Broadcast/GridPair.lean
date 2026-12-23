import Broadcast.Pair
import Broadcast.Single
/-! Matching two-coset sets on the grid and plane. -/
open scoped ENNReal
noncomputable section
namespace Broadcast.Plane
variable {T : Set Pt} {P Q V : Pt}
theorem Single.add_of_zero (h : Single T) (hz : 0 ∈ T) {x y : Pt} (hx : x ∈ T) (hy : y ∈ T) :
    x+y ∈ T := by
  obtain ⟨p,U,W,_,rfl⟩ := h
  obtain ⟨a,ha,he⟩ := hz
  obtain ⟨b,hb,rfl⟩ := hx
  obtain ⟨c,hc,rfl⟩ := hy
  have hp : p ∈ lattice U W := by rw [eq_neg_of_add_eq_zero_left he]; exact lattice_neg ha
  exact ⟨b+(p+c),lattice_add hb (lattice_add hp hc), (add_assoc p b (p+c)).symm⟩

theorem Apart.not_single (h : Apart P Q V) (hv : 2*V.2 < Q.2) : ¬ Single (pair P Q V) := by
  intro hs
  have hx : V ∈ pair P Q V := Or.inr ⟨0,lattice_zero ..,add_zero _⟩
  exact h.double_miss hv (hs.add_of_zero (.inl (lattice_zero ..)) hx hx)

end Broadcast.Plane
namespace Broadcast.Grid
open Plane

def Single (T : Set Pt) := ∃ p u v, det u v ≠ 0 ∧ T = coset p u v
def deltaLat (t r : ℕ) := sInf {d | ∃ T, Single T ∧ Covers t r T ∧ density T = d}
def pair (p q v : Pt) := coset 0 p q ∪ coset v p q
def lifted (p q v : Pt) := Plane.pair (embed p) (embed q) (embed v)
def Split (p q v : Pt) := Apart (embed p) (embed q) (embed v)
variable {p q v : Pt} {t r : ℕ}

theorem embed_coset (v p q : Pt) :
    embed '' coset v p q = Plane.shift (embed v) (lattice (embed p) (embed q)) := by
  ext x
  constructor
  · rintro ⟨_,⟨i,j,rfl⟩,rfl⟩
    exact ⟨_,vec_mem _ _ i j,by
      ext <;> simp [embed,vec,zsmul_eq_mul] <;> ring⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,j,rfl⟩ := mem_vec.mp hx
    exact ⟨_,⟨i,j,rfl⟩,by ext <;> simp [embed,vec,zsmul_eq_mul] <;> ring⟩

theorem embed_pair (p q v : Pt) : embed '' pair p q v = lifted p q v := by
  rw [pair,Set.image_union,embed_coset,embed_coset,show embed 0 = 0 by simp [embed],shift_zero]
  rfl

theorem Single.embedded {T : Set Pt} (h : Single T) : Plane.Single (embed '' T) := by
  obtain ⟨a,u,v,hd,rfl⟩ := h
  have he : Plane.det (embed u) (embed v) = (det u v:ℝ) := by simp [Plane.det,embed,det,mul_comm]
  exact ⟨_,_,_,by rw [he]; exact_mod_cast hd,embed_coset a u v⟩

namespace Split
variable (h : Split p q v)
include h

theorem independent : det p q ≠ 0 := by
  have he : Plane.det (embed p) (embed q) = (det p q:ℝ) := by simp [Plane.det,embed,det,mul_comm]
  have hn := (Apart.det_pos h).ne'
  rw [he] at hn
  exact_mod_cast hn

theorem disjoint : Disjoint (coset 0 p q) (coset v p q) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h₁ : embed x ∈ embed '' coset 0 p q := Set.mem_image_of_mem _ hx
  have h₂ : embed x ∈ embed '' coset v p q := Set.mem_image_of_mem _ hy
  rw [embed_coset,show embed 0 = 0 by simp [embed],shift_zero] at h₁
  rw [embed_coset] at h₂
  exact Set.disjoint_left.mp (Apart.disjoint h) h₁ h₂

theorem density_eq : density (pair p q v) = 2/((p.1:ℝ)*q.2) := by
  have hh := pair_pull_density h (pair_integral _ _ _)
  rw [pair_pull] at hh
  exact hh

theorem not_single (hv : 2*v.2 < q.2) :
    ¬Single (pair p q v) ∧ ¬Plane.Single (lifted p q v) := by
  have hx : 2*(embed v).2 < (embed q).2 := by simp only [embed]; exact_mod_cast hv
  have hn : ¬Plane.Single (lifted p q v) := Apart.not_single h hx
  exact ⟨fun he => hn (embed_pair p q v ▸ he.embedded),hn⟩

end Split

theorem pair_covers (h : Plane.Covers t r (lifted p q v)) : Covers t r (pair p q v) := by
  have he := covers_pull (pair_integral p q v) h
  rw [pair_pull] at he
  exact he

end Broadcast.Grid
end
