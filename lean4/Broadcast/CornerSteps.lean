import Broadcast.Slack
/-! Read the two incident edges of a prescribed corner, allowing
bounded seam errors in a sampled plane configuration. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Long

def orient {α : Type*} [Neg α] (s : Bool) (x : α) := if s then -x else x

namespace Params
variable {a : Params} {S : Finset P} {p : P} {f : Frame} {g : ℤ}

def Edges (a : Params) (S : Finset P) (q : P) (c : Corner) (w z g : ℤ) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, ∃ s : Bool,
    |orient c.1 (u.1-q.1)-a.D| ≤ g ∧
    |orient c.1 (u.2-q.2)-orient s z| ≤ g ∧
    |orient c.2 (v.1-q.1)+orient s w| ≤ g ∧
    |orient c.2 (v.2-q.2)-a.D| ≤ g

def Approx (a : Params) (S : Finset P) (f : Frame) (g : ℤ) :=
  ¬a.Strong S f ∨
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → a.D - g ≤ max |u.1-v.1| |u.2-v.2|

namespace At
variable (h : a.At S p f)
include h

theorem tight {u v : P} (hu : u ∈ f.pts) (hv : v ∈ f.pts) (i : Bool)
    (hl : axis i u < axis i p) (hr : axis i p ≤ axis i v)
    (hs : axis (!i) p ≤ axis (!i) u ↔ axis (!i) p ≤ axis (!i) v)
    (hw : a.Approx S f g) (hg : 0 ≤ g) (hb : g ≤ 11) :
    a.D-g ≤ axis i v-axis i u ∧ axis i v-axis i u ≤ a.D := by
  refine ⟨?_,h.no_gap hu hv i hl hr hs⟩
  rcases hw with hw|hw
  · rw [h.seam hu hv i hl hr hs hw]; omega
  have hn : u ≠ v := fun he => by rw [he] at hl; omega
  have hh := hw _ (h.near hu).1 _ (h.near hv).1 hn
  have ht : |axis (!i) u-axis (!i) v| ≤ 13*a.r := by
    have h₁ := h.lower hu (!i)
    have h₂ := h.lower hv (!i)
    have h₃ := close_axis (h.upper hu) (!i)
    have h₄ := close_axis (h.upper hv) (!i)
    rw [abs_eq_max_neg] at h₁ h₂
    rw [abs_le] at h₃ h₄ ⊢
    omega
  have := a.hr
  have := a.hd
  cases i <;> simp only [axis,Bool.not_false,Bool.not_true,ite_false,ite_true,
    Bool.false_eq_true,abs_eq_max_neg] at * <;> omega

set_option maxHeartbeats 1000000 in
theorem edges {q : P} (hq : q ∈ f.pts) (hw : a.Approx S f g) (hg : 0 ≤ g) (hb : g ≤ 11) :
    a.Edges S q (sector p q) (a.width f) (a.height f) g := by
  have hd := a.pos
  have h₀ := h.bounds
  have w : f.w ∈ f.pts := by simp
  have e : f.e ∈ f.pts := by simp
  have s : f.s ∈ f.pts := by simp
  have n : f.n ∈ f.pts := by simp
  have hw' := (h.near w).1
  have he' := (h.near e).1
  have hs' := (h.near s).1
  have hn' := (h.near n).1
  have hw₁ : ¬p.1 ≤ f.w.1 := by omega
  have he₁ : p.1 ≤ f.e.1 := by omega
  have hs₂ : ¬p.2 ≤ f.s.2 := by omega
  have hn₂ : p.2 ≤ f.n.2 := by omega
  rcases h.orientation with h₁|h₂
  · have ha := h.tight w s false (by simp [axis]; omega) h₁.2.2.1 (by simp [axis]; omega) hw hg hb
    have hb' := h.tight n e false h₁.2.2.2 (by simp [axis]; omega) (by simp [axis]; omega) hw hg hb
    have hc := h.tight w n true h₁.1 (by simp [axis]; omega) (by simp [axis]; omega) hw hg hb
    have hd' := h.tight s e true (by simp [axis]; omega) h₁.2.1 (by simp [axis]; omega) hw hg hb
    simp [axis] at ha hb' hc hd'
    rcases Frame.mem.mp hq with rfl|rfl|rfl|rfl
    <;> [refine ⟨_,hs',_,hn',true,?_⟩; refine ⟨_,hn',_,hs',true,?_⟩; refine ⟨_,hw',_,he',true,?_⟩; refine ⟨_,he',_,hw',true,?_⟩]
    all_goals simp [sector,orient,width,height,abs_le]; split_ifs <;> omega
  · have ha := h.tight w n false (by simp [axis]; omega) h₂.2.2.2 (by simp [axis]; omega) hw hg hb
    have hb' := h.tight s e false h₂.2.2.1 (by simp [axis]; omega) (by simp [axis]; omega) hw hg hb
    have hc := h.tight e n true h₂.2.1 (by simp [axis]; omega) (by simp [axis]; omega) hw hg hb
    have hd' := h.tight s w true (by simp [axis]; omega) h₂.1 (by simp [axis]; omega) hw hg hb
    simp [axis] at ha hb' hc hd'
    rcases Frame.mem.mp hq with rfl|rfl|rfl|rfl
    <;> [refine ⟨_,hn',_,hs',false,?_⟩; refine ⟨_,hs',_,hn',false,?_⟩; refine ⟨_,he',_,hw',false,?_⟩; refine ⟨_,hw',_,he',false,?_⟩]
    all_goals simp [sector,orient,width,height,abs_le]; split_ifs <;> omega

end At
end Params
end Broadcast.Long
end
