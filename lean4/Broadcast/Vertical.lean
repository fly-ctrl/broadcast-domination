import Broadcast.ShortSpan
/-! One common ray-test calculation for the two choices of x. -/
open Finset
noncomputable section
namespace Broadcast.Plane.Test.Case
variable {t r p q z w x : ℝ} (h : Case t r p q z w)
include h

theorem ray_test (hs : 2*t-r < w) (hx : 0 ≤ x) (hx' : x+t ≤ 2*p) (hn : t ≤ p+z+x)
    (hl : x+t ≤ p+z ∨ 2*t ≤ 2*w-q) :
    r ≤ 2*t-w + max (t-(p-x)) 0 + max (t-(p+x)) 0 := by
  have hv : t < w := by linarith [h.ht]
  have hp := h.third
  have he := test h x (w-t) {(0,0),(1,0),(-1,0)} (by
    intro i j k
    have h1 : ¬ (i ≥ 0 ∧ j ≥ 1) := by
      rintro ⟨hi,hj⟩
      have hu := k.NE h (a:=0) (b:=1) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hv,hp,hx,hx',hn,h.tpos]
    have h2 : ¬ (i ≤ -1 ∧ j ≥ 1) := by
      rintro ⟨hi,hj⟩
      have hu := k.NW h (a:=-1) (b:=1) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hv,hp,hx,hx',hn,h.tpos]
    have h3 : ¬ (i ≤ 0 ∧ j ≤ -1) := by
      rintro ⟨hi,hj⟩
      have hu := k.SW h (a:=0) (b:=-1) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hv,hp,hx,hx',hn,h.tpos]
    have h4 : ¬ (i ≥ 2 ∧ j ≤ 0) := by
      rintro ⟨hi,hj⟩
      have hu := k.SE h (a:=2) (b:=0) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hv,hp,hx,hx',hn,h.tpos]
    have h5 : ¬ (i ≤ -2 ∧ j ≥ 0) := by
      rintro ⟨hi,hj⟩
      have hu := k.NW h (a:=-2) (b:=0) (by exact_mod_cast hi) (by exact_mod_cast hj)
      linarith only [hu,hv,hp,hx,hx',hn,h.tpos]
    have h₆ : ¬ (i=1 ∧ j ≤ -1) := by
      rintro ⟨rfl,hj⟩
      rcases hl with hl|hl
      · have hu := k.SE h (a:=1) (b:=-1) (by norm_num) (by exact_mod_cast hj)
        linarith
      · have hu := k.SW h (a:=1) (b:=-1) (by norm_num) (by exact_mod_cast hj)
        linarith
    simp only [mem_insert,mem_singleton,Prod.mk.injEq]
    omega)
  norm_num [sum_insert,atIdx_def] at he
  have h₁ := proj_y t x (w-t) 0 0 (w-t) (by left; linarith)
  rw [max_eq_left (by linarith [h.height] : 0 ≤ t-(w-t))] at h₁
  have h₂ := proj_x t x (w-t) p q (p-x) (.inr le_rfl)
  have h₃ := proj_x t x (w-t) (-p) (-q) (p+x) (by left; linarith)
  linarith only [h₁,h₂,h₃,he]

theorem span (hs : 2*t-r < w) : t ≤ p+z := by
  by_contra! ha
  have hb : q+w/2 < t := lt_of_not_ge (h.short_high ha)
  have hw := h.very_high ha
  have he := h.ray_test hs (x:=t-p-z) (by linarith)
    (by linarith [h.hz,h.third]) (by linarith) (.inr (by linarith [h.tpos]))
  rw [max_eq_left (by linarith [h.hz] : 0 ≤ t-(p-(t-p-z))),
      max_eq_left (by linarith [h.hz] : 0 ≤ t-(p+(t-p-z)))] at he
  have := h.exclude_two (by linarith) hb
  linarith [h.hz]

theorem first_probe (hs : 2*t-r < w) : p < t ∧ 2*p+w ≤ 4*t-r := by
  have hl := h.span hs
  have he := h.ray_test hs (x:=0) le_rfl (by linarith [h.third,h.tpos])
    (by linarith) (.inl (by linarith))
  rw [sub_zero,add_zero] at he
  rcases le_total t p with hu|hu
  · rw [max_eq_right (by linarith : t-p ≤ 0)] at he
    linarith
  · rw [max_eq_left (sub_nonneg.mpr hu)] at he
    constructor <;> linarith

end Broadcast.Plane.Test.Case
end
