import Broadcast.Realize
import Broadcast.Translate
import Broadcast.GridLattice

/-! A union of a horizontal-period lattice and one translate. The
plane and grid use the same point set when the three vectors are integral. -/
open Filter Topology Set
open scoped ENNReal
noncomputable section
namespace Broadcast.Plane

def pair (P Q V : Pt) := lattice P Q ∪ shift V (lattice P Q)
structure Apart (P Q V : Pt) : Prop where
  px : 0 < P.1
  py : P.2 = 0
  vy : 0 < V.2
  vq : V.2 < Q.2

variable {P Q V : Pt}
namespace Apart
variable (h : Apart P Q V)
include h

theorem det_pos : 0 < det P Q := by
  rw [det,h.py,mul_zero,sub_zero]; exact mul_pos h.px (h.vy.trans h.vq)

theorem miss {X : Pt} (hl : 0 < X.2) (hu : X.2 < Q.2) : X ∉ lattice P Q := by
  intro hx
  obtain ⟨i,j,rfl⟩ := mem_lattice.mp hx
  dsimp only at hl hu
  rw [h.py,zero_mul,zero_add] at hl hu
  have hp := h.vy.trans h.vq
  have h₁ : (0:ℝ) < j := pos_of_mul_pos_right hl hp.le
  have h₂ : (j:ℝ) < 1 := (mul_lt_mul_iff_right₀ hp).mp (by simpa)
  norm_cast at h₁ h₂
  omega

theorem disjoint : Disjoint (lattice P Q) (shift V (lattice P Q)) := by
  apply Set.disjoint_left.mpr
  rintro _ hx ⟨x,hx',rfl⟩
  have hh := lattice_add hx (lattice_neg hx')
  exact h.miss h.vy h.vq (by simpa using hh)

theorem double_miss (hv : 2*V.2 < Q.2) : V+V ∉ pair P Q V := by
  rintro (he|⟨x,hx,he⟩)
  · exact h.miss (by simp only [Prod.snd_add]; linarith [h.vy])
      (by simp only [Prod.snd_add]; linarith) he
  · exact h.miss h.vy h.vq ((add_left_cancel he) ▸ hx)

theorem finite : Local (pair P Q V) := by
  intro n hn
  have hl := lattice_local h.det_pos.ne'
  rw [pair,union_inter_distrib_right]
  exact (hl n hn).union (hl.shifted V n hn)

theorem limit : Tendsto (ratio (pair P Q V)) atTop (𝓝 (2/(P.1*Q.2))) := by
  have hl := lattice_local h.det_pos.ne'
  have hd := lattice_limit h.det_pos.ne'
  have he := hd.add (shift_limit hl hd V)
  rw [← add_div,one_add_one_eq_two,abs_of_pos h.det_pos,det,h.py,mul_zero,sub_zero] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop 0] with n hn
  have hdis : Disjoint (lattice P Q ∩ square n) (shift V (lattice P Q) ∩ square n) :=
    h.disjoint.mono inter_subset_left inter_subset_left
  simp only [ratio,count,pair,union_inter_distrib_right,ncard_union_eq hdis
    (hl n hn) (hl.shifted V n hn),Nat.cast_add,add_div]

theorem density_eq : density (pair P Q V) = ENNReal.ofReal (2/(P.1*Q.2)) :=
  (ENNReal.tendsto_ofReal h.limit).limsup_eq

end Apart

theorem pair_integral (p q v : Grid.Pt) : Integral (pair (embed p) (embed q) (embed v)) := by
  have he := integral_lattice (show embed p ∈ Set.range embed from ⟨p,rfl⟩)
    (show embed q ∈ Set.range embed from ⟨q,rfl⟩)
  rintro x (hx|⟨x,hx,rfl⟩)
  · exact he hx
  · obtain ⟨y,rfl⟩ := he hx
    exact ⟨v+y,by simp [embed]⟩

theorem pair_pull_density (h : Apart P Q V) (hi : Integral (pair P Q V)) :
    Grid.density (pull (pair P Q V)) = 2/(P.1*Q.2) := by
  have he := h.limit.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine Tendsto.limsup_eq (he.congr' (Eventually.of_forall ?_))
  intro n
  simp [ratio,Grid.ratio,count_pull hi]

theorem pair_pull (p q v : Grid.Pt) : pull (pair (embed p) (embed q) (embed v)) =
    Grid.coset 0 p q ∪ Grid.coset v p q := by
  have hh : pull (shift (embed v) (lattice (embed p) (embed q))) = Grid.coset v p q := by
    ext x
    have hx : embed (x-v) = -embed v + embed x := by simp [embed,sub_eq_neg_add]
    rw [pull,Set.mem_preimage,shift,Set.image_add_left,Set.mem_preimage,← hx,
      ← show x-v ∈ pull (lattice (embed p) (embed q)) ↔
        embed (x-v) ∈ lattice (embed p) (embed q) from Iff.rfl,Grid.pull_lattice]
    rw [Grid.mem_coset,Grid.mem_coset]
    apply exists_congr
    intro i
    apply exists_congr
    intro j
    rw [eq_sub_iff_add_eq,zero_add]
    constructor <;> intro h <;> rw [← h] <;> abel
  rw [pair,show pull (lattice (embed p) (embed q) ∪ shift (embed v) (lattice (embed p) (embed q))) =
    pull (lattice (embed p) (embed q)) ∪ pull (shift (embed v) (lattice (embed p) (embed q))) from
    Set.preimage_union,Grid.pull_lattice,hh]

end Broadcast.Plane
end
