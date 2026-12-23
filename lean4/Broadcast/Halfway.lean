import Broadcast.Vertical
/-! The midpoint of the second vector. -/
open Finset
noncomputable section
namespace Broadcast.Plane.Test.Case
variable {t r p q z w : ℝ} (h : Case t r p q z w)
include h

theorem second_probe (hs : 2*t-r < w) : 2*(q+w) ≤ 4*t-r := by
  have hv : t < w := by linarith [h.ht]
  have hp := h.third
  have hl := h.span hs
  have hz := h.hz
  have ht := h.tpos
  have hlt := h.lt
  have he := test h (-z/2) (w/2) {(0,0),(0,1),(-1,0),(1,1),(1,0),(-1,1)} (by
    intro i j k
    have h1 : ¬ (i ≥ 0 ∧ j ≥ 2) := by
      rintro ⟨hi,hj⟩
      have hu := k.NE h (a:=0) (b:=2) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hv,hp,hl,hz,ht,hlt]
    have h2 : ¬ (i ≤ 0 ∧ j ≤ -1) := by
      rintro ⟨hi,hj⟩
      have hu := k.SW h (a:=0) (b:=-1) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hv,hp,hl,hz,ht,hlt]
    have h3 : ¬ (i ≤ -1 ∧ j ≥ 2) := by
      rintro ⟨hi,hj⟩
      have hu := k.NW h (a:=-1) (b:=2) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hv,hp,hl,hz,ht,hlt]
    have h4 : ¬ (i ≥ 1 ∧ j ≤ -1) := by
      rintro ⟨hi,hj⟩
      have hu := k.SE h (a:=1) (b:=-1) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hv,hp,hl,hz,ht,hlt]
    have h5 : ¬ (i ≥ 2 ∧ j ≤ 1) := by
      rintro ⟨hi,hj⟩
      have hu := k.SE h (a:=2) (b:=1) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hv,hp,hl,hz,ht,hlt]
    have h6 : ¬ (i ≤ -2 ∧ j ≥ 0) := by
      rintro ⟨hi,hj⟩
      have hu := k.NW h (a:=-2) (b:=0) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hv,hp,hl,hz,ht,hlt]
    simp only [mem_insert,mem_singleton,Prod.mk.injEq]
    omega)
  norm_num [sum_insert,atIdx_def] at he
  have h₁ := proj_y t (-z/2) (w/2) 0 0 (w/2) (by left; linarith)
  have h₂ := proj_y t (-z/2) (w/2) (-z) w (w/2) (by right; linarith)
  have h₃ := proj_y t (-z/2) (w/2) (-p) (-q) (q+w/2) (by left; linarith)
  have h₄ := proj_y t (-z/2) (w/2) (p-z) (q+w) (q+w/2) (by right; linarith)
  have h₅ := proj_x t (-z/2) (w/2) p q (p+z/2) (by right; linarith)
  have h₆ := proj_x t (-z/2) (w/2) (-p-z) (-q+w) (p+z/2) (by left; linarith)
  rw [max_eq_left (by linarith [h.height] : 0 ≤ t-w/2)] at h₁ h₂
  have h₀ : r ≤ 2*t-w+2*max (t-(q+w/2)) 0+2*max (t-(p+z/2)) 0 := by
    linarith only [he,h₁,h₂,h₃,h₄,h₅,h₆]
  have hb : t ≤ p+z/2 := by
    by_contra! hx
    rw [max_eq_left (by linarith : 0 ≤ t-(p+z/2))] at h₀
    rcases lt_or_ge (q+w/2) t with hy|hy
    · linarith only [h.exclude_two (h.first_probe hs).2 hy,hx]
    · rw [max_eq_right (by linarith : t-(q+w/2) ≤ 0)] at h₀
      linarith only [h₀,h.exclude_one]
  rw [max_eq_right (sub_nonpos.mpr hb)] at h₀
  rcases le_total (q+w/2) t with hy|hy
  · rw [max_eq_left (sub_nonneg.mpr hy)] at h₀
    linarith only [h₀]
  · rw [max_eq_right (sub_nonpos.mpr hy)] at h₀
    linarith only [h₀,hs]

end Broadcast.Plane.Test.Case
end
