import Broadcast.Seams

/-! If no seam overlaps, parity determines the exact correction of a
whole rectangle, including when both side lengths are odd. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Long.Params

def room (a : Params) (f : Frame) :=
  rect (f.w.1+(a.D+1)/2) (f.e.1-a.D/2) (f.s.2+(a.D+1)/2) (f.n.2-a.D/2)

def Match (a : Params) (f : Frame) :=
  (f.s.1-f.w.1 = a.D ∧ f.e.1-f.n.1 = a.D ∧ f.n.2-f.w.2 = a.D ∧ f.e.2-f.s.2 = a.D) ∨
  (f.n.1-f.w.1 = a.D ∧ f.e.1-f.s.1 = a.D ∧ f.n.2-f.e.2 = a.D ∧ f.w.2-f.s.2 = a.D)

namespace At
variable {a : Params} {S : Finset P} {p : P} {f : Frame} (h : a.At S p f)
include h

theorem contains : p ∈ a.room f := by
  have := h.bounds
  have := h.hp
  rw [room,mem_rect]
  exact ⟨by omega,by omega,h.hp⟩

theorem sectors {u v : P} (hu : u ∈ f.pts) (hv : v ∈ f.pts) (hn : u ≠ v) :
    ¬ ((p.1 ≤ u.1 ↔ p.1 ≤ v.1) ∧ (p.2 ≤ u.2 ↔ p.2 ≤ v.2)) :=
  fun hs => hn (h.quadrant (h.near hu) (h.near hv) (sector_eq.mpr hs))

theorem orientation :
    (f.w.2 < p.2 ∧ p.2 ≤ f.e.2 ∧ p.1 ≤ f.s.1 ∧ f.n.1 < p.1) ∨
    (p.2 ≤ f.w.2 ∧ f.e.2 < p.2 ∧ f.s.1 < p.1 ∧ p.1 ≤ f.n.1) := by
  have := a.pos
  have := h.bounds
  obtain ⟨_,d₁,d₂,d₃,d₄,_⟩ := h.distinct
  have := h.sectors (by simp) (by simp) d₁
  have := h.sectors (by simp) (by simp) d₂
  have := h.sectors (by simp) (by simp) d₃
  have := h.sectors (by simp) (by simp) d₄
  omega

theorem matched (hw : ¬ a.Strong S f) : a.Match f := by
  have hd := a.pos
  have := h.bounds
  have w : f.w ∈ f.pts := by simp
  have e : f.e ∈ f.pts := by simp
  have s : f.s ∈ f.pts := by simp
  have n : f.n ∈ f.pts := by simp
  rcases h.orientation with h₁|h₂
  · exact Or.inl ⟨h.seam w s false (by simp [axis]; omega) h₁.2.2.1 (by simp [axis]; omega) hw,
      h.seam n e false h₁.2.2.2 (by simp [axis]; omega) (by simp [axis]; omega) hw,
      h.seam w n true h₁.1 (by simp [axis]; omega) (by simp [axis]; omega) hw,
      h.seam s e true (by simp [axis]; omega) h₁.2.1 (by simp [axis]; omega) hw⟩
  · exact Or.inr ⟨h.seam w n false (by simp [axis]; omega) h₂.2.2.2 (by simp [axis]; omega) hw,
      h.seam s e false h₂.2.2.1 (by simp [axis]; omega) (by simp [axis]; omega) hw,
      h.seam e n true h₂.2.1 (by simp [axis]; omega) (by simp [axis]; omega) hw,
      h.seam s w true (by simp [axis]; omega) h₂.1 (by simp [axis]; omega) hw⟩

theorem room_area : area (a.room f) = a.width f * a.height f +
    imbalance (f.w.1+(a.D+1)/2) (f.e.1-a.D/2) *
    imbalance (f.s.2+(a.D+1)/2) (f.n.2-a.D/2) := by
  have := h.bounds
  rw [room,rect_area (by omega) (by omega)]
  unfold width height
  rw [show f.e.1-a.D/2-(f.w.1+(a.D+1)/2) = f.e.1-f.w.1-a.D by omega,
      show f.n.2-a.D/2-(f.s.2+(a.D+1)/2) = f.n.2-f.s.2-a.D by omega]

omit h in
theorem aligned {x y D : ℤ} (hxy : (x+D)%2 = y%2) :
    (x+(D+1)/2)%2 = (y-D/2)%2 := by
  rw [show x+(D+1)/2 = x+D-D/2 by omega, Int.sub_emod, Int.sub_emod y,hxy]

theorem matched_parity (hS : ∀ q ∈ S, valid q) (hw : ¬ a.Strong S f) :
    a.width f % 2 = a.D%2 ∧ a.height f % 2 = a.D%2 ∧
    (f.w.1+(a.D+1)/2)%2 = (f.n.2-a.D/2)%2 ∧
    (f.e.1-a.D/2)%2 = (f.s.2+(a.D+1)/2)%2 := by
  have h₁ := hS f.w h.hw.1.1
  have h₂ := hS f.e h.he.1.1
  have h₃ := hS f.s h.hs.1.1
  have h₄ := hS f.n h.hn.1.1
  unfold valid at h₁ h₂ h₃ h₄
  unfold width height
  have hm := h.matched hw
  have hx : f.e.1%2 = f.w.1%2 := by rcases hm with h0|h0 <;> omega
  have hy : f.n.2%2 = f.s.2%2 := by rcases hm with h0|h0 <;> omega
  refine ⟨?_,?_,aligned ?_,(aligned ?_).symm⟩
  · rw [Int.sub_emod,Int.sub_emod f.e.1,hx]; omega
  · rw [Int.sub_emod,Int.sub_emod f.n.2,hy]; omega
  · rcases hm with h0|h0 <;> omega
  · rcases hm with h0|h0 <;> omega

theorem matched_area (hS : ∀ q ∈ S, valid q) (hw : ¬ a.Strong S f) :
    area (a.room f) = a.width f * a.height f - a.D%2 := by
  obtain ⟨h₁,_,h₃,h₄⟩ := h.matched_parity hS hw
  rw [h.room_area,sub_eq_add_neg]
  congr 1
  unfold imbalance
  rw [← h₃,← h₄]
  unfold width at h₁
  rw [show f.e.1-f.w.1-a.D = (f.e.1-a.D/2)-(f.w.1+(a.D+1)/2) by omega,
    Int.sub_emod] at h₁
  have hx : (f.w.1+(a.D+1)/2)%2 = 0 ∨ (f.w.1+(a.D+1)/2)%2 = 1 := by omega
  have hy : (f.e.1-a.D/2)%2 = 0 ∨ (f.e.1-a.D/2)%2 = 1 := by omega
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy] at h₁ ⊢ <;> norm_num at h₁ ⊢ <;> omega

end At
end Broadcast.Long.Params
end
