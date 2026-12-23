import Broadcast.Extra
/-! Only the four principal corners are needed at the center. -/
open Finset
noncomputable section
namespace Broadcast.Plane.Test
variable {t r p q z w x y a b : ℝ}

theorem proj_both (h₁ : (3*p-z)/2 ≤ x-a ∨ (3*p-z)/2 ≤ a-x)
    (h₂ : (3*q+w)/2 ≤ y-b ∨ (3*q+w)/2 ≤ b-y) :
    cone t (x,y) (a,b) ≤ extra t p q z w := by
  unfold cone extra boxDist
  apply max_le_max _ le_rfl
  apply sub_le_sub_left
  apply max_le_max
  · rw [le_abs]; dsimp; rcases h₁ with h|h <;> [left;right] <;> linarith
  · rw [le_abs]; dsimp; rcases h₂ with h|h <;> [left;right] <;> linarith

theorem proj_both' (h₁ : (3*p-z)/2 ≤ y-b ∨ (3*p-z)/2 ≤ b-y)
    (h₂ : (3*q+w)/2 ≤ x-a ∨ (3*q+w)/2 ≤ a-x) :
    cone t (x,y) (a,b) ≤ extra t p q z w := by
  rw [show cone t (x,y) (a,b) = cone t (y,x) (b,a) by simp [cone,boxDist,max_comm]]
  exact proj_both h₁ h₂

namespace Case
variable (h : Case t r p q z w)
include h

theorem center_all :
    r ≤ 2*max (t-(q+w)/2) 0 + 2*max (t-(p+z)/2) 0 +
      2*extra t p q z w+2*extra t w z q p := by
  have hp := h.third
  have hz := h.hz
  have hq := h.hq
  have hlt := h.lt
  have hle := h.le
  have hw := h.hw
  have ht := h.tpos
  have he := test h ((p-z)/2) ((q+w)/2)
      {(0,0),(1,1),(0,1),(1,0),(-1,0),(2,1),(1,-1),(0,2)} (by
    intro i j k
    have h1 : ¬ (i ≥ 1 ∧ j ≥ 2) := by
      rintro ⟨hi,hj⟩
      have hu := k.NE h (a:=1) (b:=2) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hp,hz,hq,hlt,hle,hw,ht]
    have h2 : ¬ (i ≤ 0 ∧ j ≤ -1) := by
      rintro ⟨hi,hj⟩
      have hu := k.SW h (a:=0) (b:=-1) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hp,hz,hq,hlt,hle,hw,ht]
    have h3 : ¬ (i ≥ 2 ∧ j ≤ 0) := by
      rintro ⟨hi,hj⟩
      have hu := k.SE h (a:=2) (b:=0) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hp,hz,hq,hlt,hle,hw,ht]
    have h4 : ¬ (i ≤ -1 ∧ j ≥ 1) := by
      rintro ⟨hi,hj⟩
      have hu := k.NW h (a:=-1) (b:=1) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hp,hz,hq,hlt,hle,hw,ht]
    have h5 : ¬ (i ≥ 0 ∧ j ≥ 3) := by
      rintro ⟨hi,hj⟩
      have hu := k.NE h (a:=0) (b:=3) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hp,hz,hq,hlt,hle,hw,ht]
    have h6 : ¬ (i ≤ 1 ∧ j ≤ -2) := by
      rintro ⟨hi,hj⟩
      have hu := k.SW h (a:=1) (b:=-2) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hp,hz,hq,hlt,hle,hw,ht]
    have h7 : ¬ (i ≥ 3 ∧ j ≤ 1) := by
      rintro ⟨hi,hj⟩
      have hu := k.SE h (a:=3) (b:=1) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hp,hz,hq,hlt,hle,hw,ht]
    have h8 : ¬ (i ≤ -2 ∧ j ≥ 0) := by
      rintro ⟨hi,hj⟩
      have hu := k.NW h (a:=-2) (b:=0) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hp,hz,hq,hlt,hle,hw,ht]
    simp only [mem_insert,mem_singleton,Prod.mk.injEq]
    omega)
  norm_num [sum_insert,atIdx_def] at he
  have h₁ := proj_y t ((p-z)/2) ((q+w)/2) 0 0 ((q+w)/2) (by left; linarith)
  have h₂ := proj_y t ((p-z)/2) ((q+w)/2) (p-z) (q+w) ((q+w)/2) (by right; linarith)
  have h₃ := proj_x t ((p-z)/2) ((q+w)/2) (-z) w ((p+z)/2) (by left; linarith)
  have h₄ := proj_x t ((p-z)/2) ((q+w)/2) p q ((p+z)/2) (by right; linarith)
  have h₅ : cone t ((p-z)/2,(q+w)/2) (-p,-q) ≤ extra t p q z w :=
    proj_both (by left; linarith) (by left; linarith)
  have h₆ : cone t ((p-z)/2,(q+w)/2) (2*p-z,2*q+w) ≤ extra t p q z w :=
    proj_both (by right; linarith) (by right; linarith)
  have h₇ : cone t ((p-z)/2,(q+w)/2) (p+z,q+-w) ≤ extra t w z q p :=
    proj_both' (by left; linarith) (by right; linarith)
  have h₈ : cone t ((p-z)/2,(q+w)/2) (-(2*z),2*w) ≤ extra t w z q p :=
    proj_both' (by right; linarith) (by left; linarith)
  linarith only [he,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem center : r ≤ 2*max (t-(q+w)/2) 0 + 2*max (t-(p+z)/2) 0 := by
  have he := h.center_all
  by_cases h₁ : 0 < extra t p q z w
  · have h₂ : extra t w z q p ≤ 0 := le_of_not_gt (h.extras_not_both h₁)
    exact (h.extra_left h₁ (by linarith)).elim
  by_cases h₂ : 0 < extra t w z q p
  · exact (h.extra_right h₂ (by linarith)).elim
  linarith

theorem core_spans (hu : w ≤ 2*t-r) : 2*t-r < p+z ∧ 2*t-r < q+w := by
  have hh : (2*t-r)^2 < p*w+q*z := lt_of_lt_of_le
    (by unfold first; linarith [sq_pos_of_pos h.hr] : (2*t-r)^2 < first t r) h.h₁
  have hd : 0 ≤ 2*t-r := by linarith [h.hw,h.hp]
  have hq := h.le.trans (h.hw.trans hu)
  have hz := h.lt.le.trans (h.hw.trans hu)
  constructor
  · by_contra! he
    nlinarith only [hh,mul_le_mul_of_nonneg_left he hd,mul_le_mul_of_nonneg_left hu h.hp.le,
      mul_le_mul_of_nonneg_right hq h.hz]
  · by_contra! he
    nlinarith only [hh,mul_le_mul_of_nonneg_left he hd,
      mul_le_mul_of_nonneg_right (h.hw.trans hu) (h.hp.le.trans h.hw),mul_le_mul_of_nonneg_left hz h.hq]

theorem sum_probe : p+q+z+w ≤ 4*t-r := by
  have he := h.center
  rcases le_or_gt w (2*t-r) with hu|hu
  · obtain ⟨hx,hy⟩ := h.core_spans hu
    rw [max_def,max_def] at he
    split_ifs at he <;> linarith [h.hr]
  · have hp := (h.first_probe hu).1
    have hq := h.second_probe hu
    rw [max_eq_left (by linarith [h.hr] : 0 ≤ t-(q+w)/2),
      max_eq_left (by linarith [h.lt] : 0 ≤ t-(p+z)/2)] at he
    linarith

end Case
end Broadcast.Plane.Test
end
