import Broadcast.Center
/-! Optimizing the reduced determinant. In each branch we only need
to inspect bases already at or above both proposed bounds. -/
noncomputable section
namespace Broadcast.Plane.Test
variable {t r p q z w : ℝ}

def shape₁ (t r : ℝ) := basis (2*t-r) (r/2) (r/2) (2*t-r)
def shape₂ (t r : ℝ) := basis (5*(4*t-r)/16) (2*(4*t-r)/16)
  (3*(4*t-r)/16) (6*(4*t-r)/16)

theorem area₁ (t r : ℝ) : area (2*t-r) (r/2) (r/2) (2*t-r) = first t r := by
  unfold area first; ring
theorem area₂ (t r : ℝ) : area (5*(4*t-r)/16) (2*(4*t-r)/16)
    (3*(4*t-r)/16) (6*(4*t-r)/16) = second t r := by
  unfold area second; ring

namespace Case
variable (h : Case t r p q z w)
include h

theorem one (hu : w ≤ 2*t-r) :
    p=2*t-r ∧ q=r/2 ∧ z=r/2 ∧ w=2*t-r := by
  have he := h.sum_probe
  have hm := h.spread
  have hd := h.h₁
  unfold area first at hd
  have hl : 0 ≤ q+z := add_nonneg h.hq h.hz
  have hs := mul_self_le_mul_self hl (show q+z ≤ 4*t-r-(p+w) by linarith)
  have hp : 0 < p+w-r := by linarith [h.tpos,h.ht]
  have hv : p+w=2*(2*t-r) := by
    by_contra hn
    have hx := mul_pos (show 0 < 2*(2*t-r)-(p+w) by
      linarith [h.hw,lt_of_le_of_ne (show p+w ≤ 2*(2*t-r) by linarith [h.hw]) hn]) hp
    linarith only [hx,hd,hs,sq_nonneg (p-w),sq_nonneg (q-z)]
  have ha : p = 2*t-r := by linarith [h.hw]
  have hb : w = 2*t-r := by linarith
  rw [ha,hb] at hd
  have hf := mul_self_le_mul_self hl (show q+z ≤ r by linarith)
  have hg : q=z := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith only [hd,hf]) (sq_nonneg _)))
  have hh : q = r/2 := by
    rw [← hg] at hd
    by_contra hn
    have hi := lt_of_le_of_ne (show q ≤ r/2 by linarith) hn
    nlinarith only [hd,mul_self_lt_mul_self h.hq hi]
  exact ⟨ha,hh,hg.symm.trans hh,hb⟩

def obj (C p q w : ℝ) := p*w+q*(C-p-q-w)
theorem two (hu : 2*t-r < w) :
    p=5*(4*t-r)/16 ∧ q=2*(4*t-r)/16 ∧ z=3*(4*t-r)/16 ∧ w=6*(4*t-r)/16 := by
  let C := 4*t-r
  let Q := C/2-w
  let P := (C-w)/2
  have he := h.sum_probe
  have h₁ := (h.first_probe hu).2
  have h₂ := h.second_probe hu
  have hp : p ≤ P := by unfold P C; linarith
  have hq : q ≤ Q := by unfold Q C; linarith
  have hs : area p q z w ≤ obj C p q w := by
    unfold area obj
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by unfold C; linarith) h.hq)
  have hz : 0 < C-p-w-Q-q := by
    have hl : p < w := h.core.trans_lt hu
    unfold Q C at *; linarith
  have hx : 0 < w-Q := by unfold Q C; linarith [h.ht,h.tpos]
  have hu' : obj C p q w ≤ obj C p Q w := by
    unfold obj
    linarith only [mul_nonneg (sub_nonneg.mpr hq) hz.le]
  have hv' : obj C p Q w ≤ obj C P Q w := by
    unfold obj
    linarith only [mul_nonneg (sub_nonneg.mpr hp) hx.le]
  have hm : obj C P Q w = second t r - (w-3*C/8)^2 := by unfold obj P Q second C; ring
  have hr := h.h₂
  have hb : area p q z w = obj C P Q w := le_antisymm (hs.trans (hu'.trans hv'))
    (by linarith only [hm,hr,sq_nonneg (w-3*C/8)])
  have hw : w = 6*C/16 := by
    have hh := sq_eq_zero_iff.mp (show (w-3*C/8)^2 = 0 by
      linarith only [hm,hr,hb,sq_nonneg (w-3*C/8)])
    linarith
  have ha : p = P := by
    by_contra hn
    have hl := mul_pos (sub_pos.mpr (lt_of_le_of_ne hp hn)) hx
    unfold obj at hs hu' hb
    linarith only [hs,hu',hb,hl]
  have hf : q = Q := by
    by_contra hn
    have hl := mul_pos (sub_pos.mpr (lt_of_le_of_ne hq hn)) hz
    unfold obj at hs hv' hb
    linarith only [hs,hv',hb,hl]
  have hz' : z = C-p-q-w := by
    apply mul_left_cancel₀ (show q ≠ 0 by unfold Q at hf; unfold C at *; linarith [h.ht,h.tpos])
    rw [← ha,← hf] at hb
    unfold area obj at hb
    exact add_left_cancel hb
  change p=5*C/16 ∧ q=2*C/16 ∧ z=3*C/16 ∧ w=6*C/16
  unfold P at ha; unfold Q at hf
  exact ⟨by linarith,by linarith,by linarith,hw⟩

theorem rigid :
    (basis p q z w = shape₁ t r ∧ area p q z w = first t r) ∨
    (basis p q z w = shape₂ t r ∧ area p q z w = second t r) := by
  rcases le_or_gt w (2*t-r) with hu|hu
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h.one hu
    exact .inl ⟨rfl,area₁ ..⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h.two hu
    exact .inr ⟨rfl,area₂ ..⟩

end Case

theorem rigid {U V : Pt} (hd : det U V ≠ 0) (hr : 0 < r) (ht : r ≤ t)
    (hc : ∀ x, Served t r (lattice U V) x) (hh : goal t r ≤ |det U V|) :
    ∃ s : Motion, (s.act '' lattice U V = shape₁ t r ∧ |det U V| = first t r) ∨
      (s.act '' lattice U V = shape₂ t r ∧ |det U V| = second t r) := by
  obtain ⟨s,p,q,z,w,h,hb,he⟩ := reduced hd
  rw [← he,goal,max_le_iff] at hh
  have hu : Case t r p q z w := ⟨h,hr,ht,by rw [hb]; exact s.served hc,hh.1,hh.2⟩
  exact ⟨s,by rw [← hb,← he]; exact hu.rigid⟩

theorem bound {U V : Pt} (hd : det U V ≠ 0) (hr : 0 < r) (ht : r ≤ t)
    (hc : ∀ x, Served t r (lattice U V) x) : |det U V| ≤ goal t r := by
  by_contra! h
  obtain ⟨s,⟨_,he⟩|⟨_,he⟩⟩ := rigid hd hr ht hc h.le
  · exact h.not_ge (he.trans_le (le_max_left ..))
  · exact h.not_ge (he.trans_le (le_max_right ..))

end Broadcast.Plane.Test
end
