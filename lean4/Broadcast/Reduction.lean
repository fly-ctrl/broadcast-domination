import Broadcast.Primitive
/-! A normalized reduced basis in maximum-distance coordinates. -/
noncomputable section
namespace Broadcast.Plane

def basis (p q z w : ℝ) := lattice (p,q) (-z,w)
def area (p q z w : ℝ) := p*w+q*z

theorem det_basis (p q z w : ℝ) : det (p,q) (-z,w) = area p q z w := by
  dsimp [det,area]; ring

structure Reduced (p q z w : ℝ) : Prop where
  hp : 0 < p
  hq : 0 ≤ q
  hz : 0 ≤ z
  le : q ≤ p
  lt : z < p
  hw : p ≤ w
  shortest : Shortest (basis p q z w) (p,q)

variable {U V B : Pt} {p q z w : ℝ}

theorem size_normal (hq : 0 ≤ q) (hpq : q ≤ p) : size (p,q) = p := by
  rw [size,abs_of_nonneg (hq.trans hpq),abs_of_nonneg hq,max_eq_left hpq]

theorem adjusted (hp : 0 < p) (q : ℝ) (B : Pt) :
    ∃ z w : ℝ, 0 ≤ z ∧ z < p ∧ basis p q z w = lattice (p,q) B ∧
      area p q z w = det (p,q) B := by
  let i := ⌈B.1/p⌉
  have h₁ : B.1 ≤ i*p := (div_le_iff₀ hp).mp (Int.le_ceil _)
  have h₂ := (mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (B.1/p)) hp)
  rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at h₂
  have he : vec (p,q) B (-i) 1 = (-(i*p-B.1),B.2-q*i) := by
    ext <;> simp [vec] <;> ring
  have hh := adjust_basis (p,q) B (-i)
  rw [he,det_basis] at hh
  exact ⟨i*p-B.1,B.2-q*i,sub_nonneg.mpr h₁,by dsimp [i]; linarith,hh⟩

theorem reduced_of_shortest (hq : 0 ≤ q) (hle : q ≤ p) (hz : 0 ≤ z) (hlt : z < p)
    (hh : 0 < area p q z w) (hs : Shortest (basis p q z w) (p,q)) : Reduced p q z w := by
  have hp := hz.trans_lt hlt
  refine ⟨hp,hq,hz,hle,hlt,?_,hs⟩
  have hv : ((-z,w):Pt) ≠ 0 := by
    intro he
    rw [← det_basis,he] at hh
    simp [det] at hh
  have hm := hs.2.2 _ (lattice_B ..) hv
  rw [size_normal hq hle,size,abs_neg,abs_of_nonneg hz,le_max_iff] at hm
  have hw := hm.resolve_left hlt.not_ge
  rw [le_abs] at hw
  rcases hw with h|h
  · exact h
  · unfold area at hh
    have hu := mul_le_mul_of_nonneg_right hle hz
    nlinarith

theorem reduce_shortest (hd : det U V ≠ 0) (hs : Shortest (lattice U V) (p,q))
    (hq : 0 ≤ q) (hle : q ≤ p) :
    ∃ z w, Reduced p q z w ∧ basis p q z w = lattice U V ∧ area p q z w = |det U V| := by
  have hp := size_pos hs.2.1
  rw [size_normal hq hle] at hp
  obtain ⟨B,hb,he⟩ := orient_basis hd hs
  obtain ⟨z,w,hz,hlt,h₁,h₂⟩ := adjusted hp q B
  have h₃ := h₁.trans hb
  have h₄ := h₂.trans he
  exact ⟨z,w,reduced_of_shortest hq hle hz hlt (by rw [h₄]; exact abs_pos.mpr hd)
    (by rwa [h₃]),h₃,h₄⟩

theorem reduced (hd : det U V ≠ 0) :
    ∃ s : Motion, ∃ p q z w : ℝ, Reduced p q z w ∧
      basis p q z w = s.act '' lattice U V ∧ area p q z w = |det U V| := by
  obtain ⟨A,h⟩ := shortest_exists hd
  obtain ⟨s,hq,hle⟩ := Motion.triangle A
  have hs := h.map s
  rw [s.lattice_eq] at hs
  have he := s.det_eq U V
  have hd' := abs_pos.mp ((abs_pos.mpr hd).trans_eq he.symm)
  obtain ⟨z,w,hr,h₁,h₂⟩ := reduce_shortest hd' (show Shortest _ ((s.act A).1,(s.act A).2) from hs) hq hle
  exact ⟨s,_,_,z,w,hr,h₁.trans (s.lattice_eq ..).symm,h₂.trans he⟩

namespace Reduced
variable (h : Reduced p q z w)
include h

theorem positive : 0 < area p q z w :=
  add_pos_of_pos_of_nonneg (mul_pos h.hp (h.hp.trans_le h.hw)) (mul_nonneg h.hq h.hz)

theorem det_pos : 0 < det (p,q) (-z,w) := by rw [det_basis]; exact h.positive

theorem minimal (x : Pt) (hx : x ∈ basis p q z w) (hn : x ≠ 0) : p ≤ size x := by
  simpa only [size_normal h.hq h.le] using h.shortest.2.2 x hx hn

end Reduced
end Broadcast.Plane
end
