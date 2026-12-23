import Broadcast.Exclude
/-! The high q case at (0,w/2). -/
open Finset
noncomputable section
namespace Broadcast.Plane.Test
variable {t r p q z w x y : ℝ}

theorem proj_x (t x y a b d : ℝ) (hh : d ≤ x-a ∨ d ≤ a-x) :
    cone t (x,y) (a,b) ≤ max (t-d) 0 := proj _ _ _ _ _ _ (by tauto)

theorem proj_y (t x y a b d : ℝ) (hh : d ≤ y-b ∨ d ≤ b-y) :
    cone t (x,y) (a,b) ≤ max (t-d) 0 := proj _ _ _ _ _ _ (by tauto)

theorem zero_y {a b : ℝ} (h : t ≤ y-b ∨ t ≤ b-y) : cone t (x,y) (a,b) ≤ 0 := by
  simpa using (proj_y t x y a b t h)

theorem zero_x {a b : ℝ} (h : t ≤ x-a ∨ t ≤ a-x) : cone t (x,y) (a,b) ≤ 0 := by
  simpa using (proj_x t x y a b t h)

namespace Case
variable (h : Case t r p q z w)
include h

theorem short_high (ha : p+z < t) (hb : t ≤ q+w/2) : False := by
  have hc := h.very_high ha
  have hp := h.third
  have ht := h.tpos
  have hq := h.le
  have hz := h.hz
  have he := test h 0 (w/2) {(0,0),(0,1),(1,0),(-1,1),(1,-1),(-1,2)} (by
    intro i j k
    have h1 : ¬ (i ≥ 0 ∧ j ≥ 2) := by
      rintro ⟨hi,hj⟩
      have hu := k.NE h (a:=0) (b:=2) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hc,hp,ht,hq,hz,ha,hb]
    have h2 : ¬ (i ≥ 1 ∧ j ≥ 1) := by
      rintro ⟨hi,hj⟩
      have hu := k.NE h (a:=1) (b:=1) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hc,hp,ht,hq,hz,ha,hb]
    have h3 : ¬ (i ≤ 0 ∧ j ≤ -1) := by
      rintro ⟨hi,hj⟩
      have hu := k.SW h (a:=0) (b:=-1) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hc,hp,ht,hq,hz,ha,hb]
    have h4 : ¬ (i ≤ -1 ∧ j ≤ 0) := by
      rintro ⟨hi,hj⟩
      have hu := k.SW h (a:=-1) (b:=0) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hc,hp,ht,hq,hz,ha,hb]
    have h5 : ¬ (i ≥ 2 ∧ j ≤ 0) := by
      rintro ⟨hi,hj⟩
      have hu := k.SE h (a:=2) (b:=0) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hc,hp,ht,hq,hz,ha,hb]
    have h6 : ¬ (i ≤ -2 ∧ j ≥ 1) := by
      rintro ⟨hi,hj⟩
      have hu := k.NW h (a:=-2) (b:=1) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hc,hp,ht,hq,hz,ha,hb]
    have h7 : ¬ (i ≤ 1 ∧ j ≤ -2) := by
      rintro ⟨hi,hj⟩
      have hu := k.SW h (a:=1) (b:=-2) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hc,hp,ht,hq,hz,ha,hb]
    have h8 : ¬ (i ≥ -1 ∧ j ≥ 3) := by
      rintro ⟨hi,hj⟩
      have hu := k.NE h (a:=-1) (b:=3) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hc,hp,ht,hq,hz,ha,hb]
    simp only [mem_insert,mem_singleton,Prod.mk.injEq]
    omega)
  norm_num [sum_insert,atIdx_def] at he
  have h₁ := proj_y t 0 (w/2) 0 0 (w/2) (by left; linarith)
  have h₂ := proj_y t 0 (w/2) (-z) w (w/2) (by right; linarith)
  have h₃ := proj_x t 0 (w/2) p q p (by right; linarith)
  have h₄ := proj_x t 0 (w/2) (-p-z) (-q+w) (p+z) (by left; linarith)
  rw [max_eq_left (by linarith [h.height] : 0 ≤ t-w/2)] at h₁ h₂
  rw [max_eq_left (by linarith : 0 ≤ t-p)] at h₃
  rw [max_eq_left (by linarith : 0 ≤ t-(p+z))] at h₄
  by_cases hu : t ≤ 3*w/2-q
  · have h₅ : cone t (0,w/2) (p+z,q+-w) ≤ 0 := zero_y (by left; linarith)
    have h₆ : cone t (0,w/2) (-p-2*z,-q+2*w) ≤ 0 := zero_y (by right; linarith)
    linarith only [he,h₁,h₂,h₃,h₄,h₅,h₆,h.exclude_one]
  · have h₅ := proj_x t 0 (w/2) (p+z) (q+-w) (p+z) (by right; linarith)
    have h₆ := proj_x t 0 (w/2) (-p-2*z) (-q+2*w) (p+z) (by left; linarith)
    rw [max_eq_left (by linarith : 0 ≤ t-(p+z))] at h₅ h₆
    linarith only [he,h₁,h₂,h₃,h₄,h₅,h₆,h.exclude_three ha (lt_of_not_ge hu),hz]

end Case
end Broadcast.Plane.Test
end
