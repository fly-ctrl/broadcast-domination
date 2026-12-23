import Broadcast.Lens
/-! The exact and weakened pair bounds from §26. -/
open Finset
noncomputable section
namespace Broadcast.Grid.Index

def side (t r : ℕ) (p : ℤ) (i : ℕ) := D t r - max p |2*(i:ℤ)+1-r|
def cost (t r : ℕ) (p : ℤ) := ∑ i ∈ range r, (side t r p i)^2
def excess (t r : ℕ) (m : ℤ) := 3*(D t r)^2+(r:ℤ)^2+2-3*m
variable {t r : ℕ} {p q z w : ℤ}

theorem six_mass (ht : r ≤ t) :
    6*(mass t r : ℤ) = r*(3*(D t r)^2+(r:ℤ)^2+2) := by
  have h : 6*(mass t r:ℝ) = r*(3*(2*(t:ℝ)-r)^2+(r:ℝ)^2+2) := by
    rw [mass_formula ht]; ring
  unfold D
  exact_mod_cast h

namespace Case
variable (h : Case t r p q z w)
include h

theorem level {i : ℕ} (hi : i < r) :
    (side t r p i)^2 ≤ 2*((lens t r i (U p q)).card:ℤ) := by
  rw [lens_eq h.ht h.hpq hi]
  have he : side t r p i = len ((t:ℤ)-i-1) ((t:ℤ)-r+i) p := by
    unfold side len D
    rw [show (t:ℤ)-i-1-((t:ℤ)-r+i) = -(2*(i:ℤ)+1-r) by ring,abs_neg]
    ring
  rw [he]
  apply area_ge h.hq h.le h.hpq
  rw [← he,side,sub_nonneg,max_le_iff,abs_le]
  have := h.short; have := h.dmin; have := h.ht
  omega

theorem bill :
    (r:ℤ)*H p q z w ≤ 2*(∑ d ∈ diamond 0 t, pay t r (U p q) d : ℕ) := by
  have h₁ : Grid.det (U p q) (V z w) ≠ 0 := by
    have := h.det_eq; have := h.toNormal.pos; omega
  have h₂ : 0 < (U p q).1+(U p q).2 := by
    have he := h.left
    rw [twist,Prod.mk.injEq] at he
    rw [he.1]; exact h.hp
  have he := average h.hc (coset_periodic h₁) (coset_periods ..).1 h₂
  have hp : (0:ℝ) < H p q z w := by exact_mod_cast h.toNormal.pos
  rw [h.density_eq h.toNormal.pos,div_mul_eq_mul_div,le_div_iff₀ hp] at he
  exact_mod_cast he

theorem budget :
    3*(∑ i ∈ range r, 2*((lens t r i (U p q)).card:ℤ)) ≤ (r:ℤ)*excess t r (H p q z w) := by
  have h₁ := mass_sum h.ht (diamond 0 t) 0
  simp_rw [← pay_add t r (U p q),sum_add_distrib,sum_cut h.ht] at h₁
  have h₂ := Int.ofNat_le.mpr h₁
  rw [Nat.cast_add] at h₂
  rw [← mul_sum,← Nat.cast_sum,excess]
  linarith only [six_mass h.ht,h.bill,h₂]

theorem pair_bound : 3*cost t r p ≤ (r:ℤ)*excess t r (H p q z w) := by
  have hs := sum_le_sum (s:=range r) (fun i hi => h.level (i:=i) (mem_range.mp hi))
  exact (mul_le_mul_of_nonneg_left hs (by decide : 0 ≤ (3:ℤ))).trans h.budget

theorem mass_bound : 0 ≤ excess t r (H p q z w) := by
  apply nonneg_of_mul_nonneg_right _ (show (0:ℤ)<r by have := h.hr; omega)
  exact le_trans (by unfold cost; positivity) h.pair_bound

theorem minimum_charge (a : ℤ) (hh : ∀ i < r, a ≤ side t r p i) (ha : 0 ≤ a) :
    3*a^2 ≤ excess t r (H p q z w) := by
  have hc : (r:ℤ)*a^2 ≤ cost t r p := by
    rw [← nsmul_eq_mul,← card_range r,← sum_const,card_range]
    unfold cost
    apply sum_le_sum
    intro i hi
    exact pow_le_pow_left₀ ha (hh i (mem_range.mp hi)) 2
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<r by have := h.hr; omega)
  linarith only [h.pair_bound,hc]

end Case
end Broadcast.Grid.Index
end
