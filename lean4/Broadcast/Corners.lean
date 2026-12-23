import Broadcast.Widths

/-! §7. A tower and a quadrant determine the entire frame. -/

open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Long

theorem sector_axes {p q u v : P} (i : Bool) :
    sector p q = sector u v ↔
      ((axis i p ≤ axis i q ↔ axis i u ≤ axis i v) ∧
      (axis (!i) p ≤ axis (!i) q ↔ axis (!i) u ≤ axis (!i) v)) := by
  rw [sector_eq]
  cases i
  · rfl
  · exact and_comm

namespace Params.At

variable {a : Params} {S : Finset P} {p : P} {f : Frame} (h : a.At S p f)
include h

theorem mate (q : P) (i : Bool) :
    ∃ z ∈ f.pts, q ≠ z ∧ (axis i p ≤ axis i q ↔ axis i p ≤ axis i z) := by
  cases i
  · obtain ⟨z,hz,he⟩ := h.all_quadrants ((sector p q).1,!(sector p q).2)
    refine ⟨z,hz,?_,?_⟩
    · rintro rfl
      simpa using congrArg Prod.snd he
    · simpa [axis,sector] using (congrArg Prod.fst he).symm
  · obtain ⟨z,hz,he⟩ := h.all_quadrants (!(sector p q).1,(sector p q).2)
    refine ⟨z,hz,?_,?_⟩
    · rintro rfl
      simpa using congrArg Prod.fst he
    · simpa [axis,sector] using (congrArg Prod.snd he).symm

theorem lower {q : P} (hq : q ∈ f.pts) (i : Bool) :
    a.D/2-12*a.r ≤ |axis i p-axis i q| := by
  obtain ⟨z,hz,hn,hs⟩ := h.mate q (!i)
  have h₁ := close_axis (h.upper hq) (!i)
  have h₂ := close_axis (h.upper hz) (!i)
  have h₃ := close_axis (h.upper hz) i
  rw [abs_le] at h₁ h₂ h₃
  have hh := a.sep_corner (h.good hq) (h.near hz).1 hn (i := !i)
    (by rw [abs_le]; omega)
  rw [Bool.not_not,abs_eq_max_neg] at hh
  rw [abs_eq_max_neg]
  omega

theorem shared_close {p' q : P} {g : Frame} (h' : a.At S p' g)
    (hq : q ∈ f.pts) (hq' : q ∈ g.pts) (hs : sector p q = sector p' q) :
    close (13*a.r) p p' := by
  have ha (i : Bool) : |axis i p-axis i p'| ≤ 13*a.r := by
    have h₁ := h.lower hq i
    have h₂ := h'.lower hq' i
    have h₃ := close_axis (h.upper hq) i
    have h₄ := close_axis (h'.upper hq') i
    have := ((sector_axes i).mp hs).1
    rw [abs_eq_max_neg] at h₁ h₂
    rw [abs_le] at h₃ h₄ ⊢
    omega
  exact ⟨ha false,ha true⟩

theorem pts_subset {p' : P} {g : Frame} (h' : a.At S p' g) (hc : close (13*a.r) p p') :
    g.pts ⊆ f.pts := by
  intro q hq
  have hu := h'.upper hq
  refine h.exhaust ⟨(h'.near hq).1,?_⟩
  rw [close_iff] at hc hu ⊢
  unfold W
  omega

theorem extrema {q : P} (hq : q ∈ f.pts) :
    (q ≠ f.w → f.w.1 < q.1) ∧ (q ≠ f.e → q.1 < f.e.1) ∧
    (q ≠ f.s → f.s.2 < q.2) ∧ (q ≠ f.n → q.2 < f.n.2) := by
  have := h.bounds
  have := a.pos
  rcases Frame.mem.mp hq with rfl|rfl|rfl|rfl <;> simp only [ne_eq,not_true_eq_false,
    false_implies,true_and,and_true] <;> omega

theorem determined {p' q : P} {g : Frame} (h' : a.At S p' g)
    (hq : q ∈ f.pts) (hq' : q ∈ g.pts) (hs : sector p q = sector p' q) :
    f = g := by
  have hc := h.shared_close h' hq hq' hs
  have hf := h.pts_subset h' hc
  have hg := h'.pts_subset h (close_symm hc)
  apply Frame.ext
  · by_contra hn
    exact lt_asymm ((h.extrema (hf (show g.w ∈ g.pts by simp))).1 (Ne.symm hn))
      ((h'.extrema (hg (show f.w ∈ f.pts by simp))).1 hn)
  · by_contra hn
    exact lt_asymm ((h.extrema (hf (show g.e ∈ g.pts by simp))).2.1 (Ne.symm hn))
      ((h'.extrema (hg (show f.e ∈ f.pts by simp))).2.1 hn)
  · by_contra hn
    exact lt_asymm ((h.extrema (hf (show g.s ∈ g.pts by simp))).2.2.1 (Ne.symm hn))
      ((h'.extrema (hg (show f.s ∈ f.pts by simp))).2.2.1 hn)
  · by_contra hn
    exact lt_asymm ((h.extrema (hf (show g.n ∈ g.pts by simp))).2.2.2 (Ne.symm hn))
      ((h'.extrema (hg (show f.n ∈ f.pts by simp))).2.2.2 hn)

end Params.At
end Broadcast.Long
end
