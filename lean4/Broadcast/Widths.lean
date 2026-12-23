import Broadcast.Frame
/-! §7. Test the horizontal and vertical minima simultaneously, with
the parity obstruction when both minimizing intervals are singletons. -/

namespace Broadcast.Long

def level (l u x : ℤ) := max (l-x) 0 + max (x-u) 0

def middle (l u x : ℤ) := (l ≤ x ∧ x ≤ u) ∨ (u ≤ x ∧ x ≤ l)

theorem level_min {l u x : ℤ} (h : middle l u x) :
    level l u x = max (l-u) 0 := by
  unfold middle at h
  unfold level
  omega

theorem clamp_mid {l u p r : ℤ} (hr : 0 ≤ r) (hl : l-p ≤ r) (hu : p-u ≤ r) :
    ∃ x, middle l u x ∧ |x-p| ≤ r := by
  refine ⟨max (min l u) (min p (max l u)),?_⟩
  rw [abs_le]
  unfold middle
  omega

theorem parity_mid {l u p r x : ℤ} (h : middle l u x) (hr : |x-p| ≤ r)
    (hne : l ≠ u) (y : ℤ) :
    ∃ z, middle l u z ∧ |z-p| ≤ r+1 ∧ z%2 = y%2 := by
  by_cases he : x%2 = y%2
  · exact ⟨x,h,by omega,he⟩
  unfold middle at h ⊢
  rw [abs_le] at hr
  by_cases hl : x < max l u
  · exact ⟨x+1,by rw [abs_le]; omega⟩
  · exact ⟨x-1,by rw [abs_le]; omega⟩

theorem dual_test {l u b t p q r : ℤ} (hr : 2 ≤ r) (hl : l-p ≤ r) (hu : p-u ≤ r)
    (hb : b-q ≤ r) (ht : q-t ≤ r)
    (test : ∀ x y : ℤ, x%2 = y%2 → |x-p| ≤ r+1 → |y-q| ≤ r+1 →
      r ≤ level l u x + level b t y) :
    r ≤ max (l-u) 0 + max (b-t) 0 := by
  obtain ⟨x,hx,hxp⟩ := clamp_mid (by omega : 0 ≤ r) hl hu
  obtain ⟨y,hy,hyq⟩ := clamp_mid (by omega : 0 ≤ r) hb ht
  by_cases h1 : l = u
  · by_cases h2 : b = t
    · subst l b
      unfold middle at hx hy
      have he : x = u := by omega
      have he' : y = t := by omega
      subst x y
      by_cases hp : u%2 = t%2
      · have hh := test u t hp (by omega) (by omega)
        simp [level] at hh
        omega
      · have hh := test (u+1) t (by omega) (by rw [abs_le] at hxp ⊢; omega) (by omega)
        unfold level at hh
        omega
    obtain ⟨z,hz,hzq,hp⟩ := parity_mid hy hyq h2 x
    rw [← level_min hx,← level_min hz]
    exact test x z hp.symm (by omega) hzq
  obtain ⟨z,hz,hzp,hp⟩ := parity_mid hx hxp h1 y
  rw [← level_min hz,← level_min hy]
  exact test z y hp hzp (by omega)

namespace Params

theorem sig_to_left (a : Params) (p q : P) (i : Bool) :
    a.sig p q ≤ max (axis i q+a.t-axis i p) 0 := by
  have h := a.sig_axis p q i
  rw [abs_eq_max_neg] at h
  omega

theorem sig_to_right (a : Params) (p q : P) (i : Bool) :
    a.sig p q ≤ max (axis i p-(axis i q-a.t)) 0 := by
  have h := a.sig_axis p q i
  rw [abs_eq_max_neg] at h
  omega

def width (a : Params) (f : Frame) := f.e.1-f.w.1-a.D
def height (a : Params) (f : Frame) := f.n.2-f.s.2-a.D

namespace At
variable {a : Params} {S : Finset P} {p : P} {f : Frame} (h : a.At S p f)
include h

theorem level_test {x y : ℤ} (hp : x%2 = y%2)
    (hx : |x-p.1| ≤ a.r+1) (hy : |y-p.2| ≤ a.r+1) :
    a.r ≤ level (f.w.1+a.t) (f.e.1-a.t) x + level (f.s.2+a.t) (f.n.2-a.t) y := by
  have hh := a.hr
  have hc : close (27*a.r/2) (x,y) p := ⟨by dsimp; omega,by dsimp; omega⟩
  refine (h.four_test (z := (x,y)) hp hc).trans ?_
  rw [add_assoc (a.sig _ f.w + _)]
  exact add_le_add
    (add_le_add (a.sig_to_left _ _ false) (a.sig_to_right _ _ false))
    (add_le_add (a.sig_to_left _ _ true) (a.sig_to_right _ _ true))

theorem size : 0 < a.width f ∧ 0 < a.height f ∧ a.width f+a.height f ≤ a.r := by
  have hp := h.bounds
  have hr := a.hr
  have he := a.he
  have hs := dual_test (l := f.w.1+a.t) (u := f.e.1-a.t) (b := f.s.2+a.t) (t := f.n.2-a.t)
    (p := p.1) (q := p.2) hr (by omega) (by omega) (by omega) (by omega)
    (fun _ _ hp hx hy => h.level_test hp hx hy)
  unfold width height
  omega

theorem upper {q : P} (hq : q ∈ f.pts) : close (a.D/2+a.r) p q := by
  have h₁ := h.bounds
  have h₂ := h.size
  have := a.hr
  have := a.pos
  unfold width height at h₂
  rw [close_iff]
  rcases Frame.mem.mp hq with rfl|rfl|rfl|rfl <;> omega

end At
end Params
end Broadcast.Long
