import Broadcast.PairBound
/-! §28, demand two. The first level alone gains the extra
checkerboard point needed to exclude length D-1. -/
open Finset
namespace Broadcast.Grid.Index
variable {t : ℕ} {p q z w : ℤ}

theorem two_value (h : Range t 2) : best t 2 = (D t 2)^2 := by
  have hu := h.upper₂
  have ha : 4 ≤ D t 2 := by unfold D; have := h.lower; omega
  have he : C t 2 = 2*D t 2+2 := by unfold C D; omega
  rw [he] at hu
  rw [best,H₁,show F 2=0 by decide,Int.natCast_zero,add_zero,max_eq_left]
  nlinarith only [hu,ha,mul_nonneg (show 0 ≤ D t 2-4 by omega)
    (show 0 ≤ 28*D t 2+76 by omega)]

namespace Case
variable (h : Case t 2 p q z w)
include h

theorem bonus (he : p = D t 2-1) (hq : q ≤ p-2) :
    4 ≤ 2*((lens t 2 0 (U p q)).card:ℤ) := by
  rw [lens_eq h.ht h.hpq (by decide),Nat.cast_zero,Nat.cast_ofNat]
  let a := (t:ℤ)-1
  have h₁ : ({(a,a),(a,a-2)} : Finset Pt) ⊆ sectionBox ((t:ℤ)-0-1) ((t:ℤ)-2+0) p q := by
    have := h.hq; have := h.lower; have := h.hpq
    unfold D at he
    norm_num at he
    have hmin : 1 ≤ q := by omega
    intro x hx
    rcases mem_insert.mp hx with hh|hh
    · subst x
      simp only [sectionBox,Long.mem_rect,Long.valid,low,high,a,and_true]; omega
    · rw [mem_singleton] at hh
      subst x
      simp only [sectionBox,Long.mem_rect,Long.valid,low,high,a]; omega
  have h₂ := card_le_card h₁
  rw [card_insert_of_notMem (by simp; omega),card_singleton] at h₂
  omega

theorem optimal_two (hh : (D t 2)^2 ≤ H p q z w) :
    p = D t 2 ∧ w = D t 2 ∧ q*z=0 ∧ H p q z w=(D t 2)^2 := by
  have hd : 4 ≤ D t 2 := by unfold D; have := h.lower; omega
  have hp := h.short
  have he := h.even
  have hu := h.minimum_charge (D t 2-p) (by
    intro i hi
    have := h.hp
    simp only [side,abs_eq_max_neg]; omega) (by omega)
  unfold excess at hu
  simp only [Nat.cast_ofNat] at hu
  have hw := h.hw
  have hq := h.hq
  have hz := h.hz
  have hle := h.le
  have hl : D t 2-1 ≤ p := by
    by_contra! hl
    nlinarith only [hh,hu,show 2 ≤ D t 2-p by omega]
  have ha : p=D t 2 := by
    by_contra! hn
    have hp' : p=D t 2-1 := by omega
    rw [show D t 2-p=1 by omega] at hu
    have hpar : (D t 2)^2%2=0 := by rw [sq,Int.mul_emod,show D t 2%2=0 by unfold D; omega]; norm_num
    have hh' : H p q z w=(D t 2)^2 := by norm_num at hu; omega
    by_cases heq : q = p
    · rw [H,heq,hp'] at hh'
      rcases le_or_gt (w+z) (D t 2+1) with ha|ha
      · nlinarith only [hh',mul_le_mul_of_nonneg_left ha (by omega : 0 ≤ D t 2-1)]
      · nlinarith only [hh',hd,mul_le_mul_of_nonneg_left (show D t 2+2 ≤ w+z by omega)
          (show 0 ≤ D t 2-1 by omega)]
    have h₀ := h.bonus hp' (by have := h.hpq; omega)
    have h₁ := h.level (by decide : 1 < 2)
    have hs : side t 2 p 1 = 1 := by simp only [side,abs_eq_max_neg]; omega
    rw [hs] at h₁
    have hb := h.budget
    rw [sum_range_succ,sum_range_one,excess,hh'] at hb
    norm_num at hb h₁
    linarith
  have hh' : H p q z w ≤ (D t 2)^2+2 := by nlinarith only [hu,sq_nonneg (D t 2-p)]
  have hb : w=D t 2 := by
    by_contra! hn
    rw [H,ha] at hh'
    nlinarith only [hh',hd,mul_nonneg hq hz,mul_le_mul_of_nonneg_left
      (show D t 2+1 ≤ w by omega) (show 0 ≤ D t 2 by omega)]
  have hc : q*z=0 := by
    have hj := h.hpq; have hk := h.hzw
    have hpar : D t 2%2=0 := by unfold D; omega
    rw [H,ha,hb] at hh'
    by_cases hl : q=0 ∨ z=0
    · exact mul_eq_zero.mpr hl
    · nlinarith only [hh',mul_le_mul (show 2 ≤ q by omega) (show 2 ≤ z by omega)
        (by decide : 0 ≤ (2:ℤ)) hq]
  exact ⟨ha,hb,hc,by rw [H,ha,hb,hc,add_zero,sq]⟩
end Case
end Broadcast.Grid.Index
