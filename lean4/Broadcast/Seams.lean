import Broadcast.Corners

/-! §7. Test an interior point beyond a putative gap. Only the two
corresponding towers can pay. A negative gap gives a large loss. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Long

def point (i : Bool) (x y : ℤ) : P := if i then (y,x) else (x,y)

@[simp] theorem point_ax (i : Bool) (x y : ℤ) : axis i (point i x y) = x := by
  cases i <;> rfl

@[simp] theorem point_tr (i : Bool) (x y : ℤ) : axis (!i) (point i x y) = y := by
  cases i <;> rfl

theorem valid_point {x y : ℤ} (hp : x % 2 = y % 2) (i : Bool) :
    valid (point i x y) := by
  cases i
  · exact hp
  · exact hp.symm

namespace Params

theorem step_out (a : Params) (p u x : ℤ) :
    ∃ y, x%2 = y%2 ∧ |y-p| ≤ 27*a.r/2 ∧
    (p ≤ u → 13*a.r ≤ y-p) ∧ (u < p → 13*a.r ≤ p-y) := by
  have := a.hr
  by_cases hs : p ≤ u
  · by_cases he : x%2 = (p+13*a.r)%2
    · exact ⟨p+13*a.r,by rw [abs_le]; omega⟩
    · exact ⟨p+13*a.r+1,by rw [abs_le]; omega⟩
  · by_cases he : x%2 = (p-13*a.r)%2
    · exact ⟨p-13*a.r,by rw [abs_le]; omega⟩
    · exact ⟨p-13*a.r-1,by rw [abs_le]; omega⟩

def Heavy (a : Params) (S : Finset P) (q : P) := a.D-13*a.r-1 ≤ a.loss S q
def Strong (a : Params) (S : Finset P) (f : Frame) := ∃ q ∈ f.pts, a.Heavy S q

namespace At
variable {a : Params} {S : Finset P} {p : P} {f : Frame} (h : a.At S p f)
include h

theorem no_gap {u v : P} (hu : u ∈ f.pts) (hv : v ∈ f.pts) (i : Bool)
    (hl : axis i u < axis i p) (hr : axis i p ≤ axis i v)
    (hs : axis (!i) p ≤ axis (!i) u ↔ axis (!i) p ≤ axis (!i) v) :
    axis i v-axis i u ≤ a.D := by
  by_contra! hg
  let x := axis i u + (a.D+1)/2
  obtain ⟨y,hp,hy,hy₁,hy₂⟩ := a.step_out (axis (!i) p) (axis (!i) u) x
  let z := point i x y
  have he := a.he
  have ha := a.hr
  have hD := a.hd
  have hx : |x-axis i p| ≤ 27*a.r/2 := by
    have h₁ := h.lower hu i
    have h₂ := close_axis (h.upper hu) i
    rw [abs_eq_max_neg] at h₁
    rw [abs_le] at h₂ ⊢
    unfold x
    omega
  have hc : close (27*a.r/2) z p := axes_close (i := i)
    (by simpa [z] using hx) (by simpa [z] using hy)
  have supply := h.ht z (valid_point hp i) (by rw [close_iff] at hc ⊢; omega)
  have hu' := h.near hu
  have hv' := h.near hv
  have hn : u ≠ v := fun h => by rw [h] at hl; omega
  have pair : ({u,v} : Finset P) ⊆ S := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl
    · exact hu'.1
    · exact hv'.1
  have onlyPair : ∑ q ∈ ({u,v} : Finset P), a.sig z q = ∑ q ∈ S, a.sig z q := by
    refine sum_subset pair ?_
    intro q hq hq'
    refine le_antisymm (le_of_not_gt ?_) (a.sig_nn _ _)
    intro hpos
    have near := a.nearby hq hc hpos
    have opp : ¬(axis (!i) p ≤ axis (!i) q ↔ axis (!i) p ≤ axis (!i) u) := by
      intro s
      apply hq'
      by_cases hb : axis i p ≤ axis i q
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (h.quadrant near hv'
          ((sector_axes i).mpr ⟨iff_of_true hb hr,s.trans hs⟩))))
      · exact mem_insert.mpr (Or.inl (h.quadrant near hu'
          ((sector_axes i).mpr ⟨iff_of_false hb (not_le.mpr hl),s⟩)))
    have ho := h.lower (h.exhaust near) (!i)
    have hk := close_axis (a.sig_pos.mp hpos) (!i)
    rw [abs_eq_max_neg] at ho
    rw [abs_le,show axis (!i) z = y from point_tr _ _ _] at hk
    omega
  unfold Supply at supply
  rw [← onlyPair, sum_insert (by simp [hn]),sum_singleton] at supply
  have sl := a.sig_to_left z u i
  have sr := a.sig_to_right z v i
  rw [show axis i z = x from point_ax _ _ _] at sl sr
  unfold x at sl sr
  omega

theorem seam {u v : P} (hu : u ∈ f.pts) (hv : v ∈ f.pts) (i : Bool)
    (hl : axis i u < axis i p) (hr : axis i p ≤ axis i v)
    (hs : axis (!i) p ≤ axis (!i) u ↔ axis (!i) p ≤ axis (!i) v)
    (hw : ¬ a.Strong S f) :
    axis i v-axis i u = a.D := by
  have hg := h.no_gap hu hv i hl hr hs
  by_contra hne
  have hn : u ≠ v := fun h => by rw [h] at hl; omega
  have hd := a.hd
  have ha := a.hr
  have ht : |axis (!i) u-axis (!i) v| ≤ 13*a.r := by
    have h₁ := h.lower hu (!i)
    have h₂ := h.lower hv (!i)
    have h₃ := close_axis (h.upper hu) (!i)
    have h₄ := close_axis (h.upper hv) (!i)
    rw [abs_eq_max_neg] at h₁ h₂
    rw [abs_le] at h₃ h₄ ⊢
    omega
  have hk : |axis i u-axis i v| < a.D := by rw [abs_lt]; omega
  have ho : (a.D-|axis i u-axis i v|)*(a.D-|axis (!i) u-axis (!i) v|)-1 ≤ a.loss S u := by
    have hv' := (h.near hv).1
    cases i
    · exact a.overlap hv' hn hk.le (ht.trans (by omega))
    · rw [mul_comm]
      exact a.overlap hv' hn (ht.trans (by omega)) hk.le
  apply hw
  refine ⟨u,hu,le_trans ?_ ho⟩
  have := mul_le_mul (show (1:ℤ) ≤ a.D-|axis i u-axis i v| by omega)
    (sub_le_sub_left ht a.D) (by omega) (by omega)
  omega
end At
end Params
end Broadcast.Long
end
