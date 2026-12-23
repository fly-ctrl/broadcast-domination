import Broadcast.Reduction
/-! Projection tests for a reduced basis. An exhaustive list of possible
positive contributors is an upper bound even when it includes inactive
towers. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Plane

def cone (t : ℝ) (x v : Pt) := max (t-boxDist x v) 0

theorem Served.bound {t r : ℝ} {T : Set Pt} {x : Pt} (h : Served t r T x)
    (s : Finset Pt) (hsub : ∀ v ∈ T, boxDist x v < t → v ∈ s) :
    r ≤ ∑ v ∈ s, cone t x v := by
  obtain ⟨u,hu,he⟩ := h
  change r ≤ ∑ v ∈ u, cone t x v at he
  rw [← sum_filter_ne_zero] at he
  apply he.trans
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => le_max_right ..)
  intro v hv
  obtain ⟨hv,hh⟩ := mem_filter.mp hv
  exact hsub v (hu v hv) (lt_of_not_ge (fun h => hh (max_eq_right (sub_nonpos.mpr h))))

namespace Test
def first (t r : ℝ) := (2*t-r)^2 + r^2/4
def second (t r : ℝ) := 9*(4*t-r)^2/64
def goal (t r : ℝ) := max (first t r) (second t r)

structure Case (t r p q z w : ℝ) : Prop extends Reduced p q z w where
  hr : 0 < r
  ht : r ≤ t
  hc : ∀ x, Served t r (basis p q z w) x
  h₁ : first t r ≤ area p q z w
  h₂ : second t r ≤ area p q z w

variable {t r p q z w x y : ℝ}
namespace Case
variable (h : Case t r p q z w)
include h

theorem tpos : 0 < t := h.hr.trans_le h.ht

theorem core : p ≤ 2*t-r := by
  by_contra! hl
  let u := (t-r+(p-(2*t-r))/2)
  have h₀ : 0 ≤ u := by unfold u; linarith [h.ht]
  have he := (h.hc (u,0)).bound {0} (by
    intro v hv hh
    by_contra! hn
    have hb := h.toReduced.minimal _ hv (by simpa using hn)
    rw [boxDist,max_lt_iff,abs_lt,abs_lt] at hh
    rw [size,le_max_iff,le_abs,le_abs] at hb
    dsimp only [u] at hh h₀
    rcases hb with (h'|h')|(h'|h') <;> linarith)
  simp [cone,boxDist,abs_of_nonneg h₀,max_eq_left h₀] at he
  rcases he with he|he <;> unfold u at * <;> linarith [h.hr]

theorem lower : 2*t-r-r/3 < p := by
  have hh : first t r ≤ |det (p,q) (-z,w)| := by
    rw [abs_of_pos h.det_pos,det_basis]; exact h.h₁
  exact Mass.shortest_bound h.ht h.hr h.det_pos.ne' h.hp h.hq h.le h.hc hh

theorem third : 2*t < 3*p := by linarith [h.lower,h.ht]
theorem height : w < 2*t := by
  have hu := Mass.mass_bound h.ht h.hr h.det_pos.ne' h.hp h.hc
  rw [abs_of_pos h.det_pos,det_basis,area] at hu
  have hv := mul_nonneg (sub_nonneg.mpr h.ht) h.hr.le
  apply lt_of_mul_lt_mul_left _ h.hp.le
  nlinarith only [hu,hv,mul_nonneg h.hq h.hz,mul_lt_mul_of_pos_left h.lower h.tpos]

theorem high : 81*t^2/64 ≤ area p q z w := by
  have h₂ := h.h₂
  unfold second at h₂
  nlinarith only [h₂,mul_nonneg (sub_nonneg.mpr h.ht)
    (show 0 ≤ 7*t-r by linarith [h.ht,h.tpos])]

theorem spread : 3*t < 2*(p+w) := by
  have hh := h.high
  unfold area at hh
  have hz := h.lt.le.trans h.hw
  have hu := mul_le_mul h.le hz h.hz h.hp.le
  by_contra! hv
  nlinarith only [hh,hu,sq_nonneg (p-w),sq_pos_of_pos h.tpos,
    mul_self_le_mul_self (by linarith [h.hw,h.hp] : 0 ≤ 2*(p+w)) hv]

end Case

def atIdx (p q z w : ℝ) (v : Grid.Pt) := mat (p,q) (-z,w) (embed v)
theorem atIdx_def (p q z w : ℝ) (i j : ℤ) : atIdx p q z w (i,j) = (i*p-j*z,i*q+j*w) := by
  ext <;> simp [atIdx,mat_apply,embed] <;> ring

structure Hit (t p q z w x y : ℝ) (i j : ℤ) : Prop where
  xl : x-t < i*p-j*z
  xu : i*p-j*z < x+t
  yl : y-t < i*q+j*w
  yu : i*q+j*w < y+t

theorem test (h : Case t r p q z w) (x y : ℝ) (s : Finset Grid.Pt)
    (hh : ∀ i j, Hit t p q z w x y i j → (i,j) ∈ s) :
    r ≤ ∑ v ∈ s, cone t (x,y) (atIdx p q z w v) := by
  have hi : Function.Injective (atIdx p q z w) :=
    (mat_bij h.det_pos.ne').1.comp embed_injective
  rw [← sum_image hi.injOn]
  apply (h.hc _).bound
  rintro _ ⟨⟨i,j⟩,rfl⟩ hd
  change boxDist (x,y) (atIdx p q z w (i,j)) < t at hd
  rw [atIdx_def,boxDist,max_lt_iff,abs_lt,abs_lt] at hd
  exact mem_image.mpr ⟨(i,j),hh i j (by dsimp at hd; constructor <;> linarith),rfl⟩

namespace Hit
variable {i j : ℤ} (h : Case t r p q z w) (k : Hit t p q z w x y i j)
include h k

theorem NE {a b : ℝ} (hi : a ≤ i) (hj : b ≤ j) : a*q+b*w < y+t :=
  lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right hi h.hq)
    (mul_le_mul_of_nonneg_right hj (h.hp.le.trans h.hw))) k.yu

theorem SW {a b : ℝ} (hi : i ≤ a) (hj : j ≤ b) : y-t < a*q+b*w :=
  lt_of_lt_of_le k.yl (add_le_add (mul_le_mul_of_nonneg_right hi h.hq)
    (mul_le_mul_of_nonneg_right hj (h.hp.le.trans h.hw)))

theorem SE {a b : ℝ} (hi : a ≤ i) (hj : j ≤ b) : a*p-b*z < x+t :=
  lt_of_le_of_lt (sub_le_sub (mul_le_mul_of_nonneg_right hi h.hp.le)
    (mul_le_mul_of_nonneg_right hj h.hz)) k.xu

theorem NW {a b : ℝ} (hi : i ≤ a) (hj : b ≤ j) : x-t < a*p-b*z :=
  lt_of_lt_of_le k.xl (sub_le_sub (mul_le_mul_of_nonneg_right hi h.hp.le)
    (mul_le_mul_of_nonneg_right hj h.hz))

end Hit

theorem proj (t x y a b d : ℝ) (hh : d ≤ x-a ∨ d ≤ a-x ∨ d ≤ y-b ∨ d ≤ b-y) :
    cone t (x,y) (a,b) ≤ max (t-d) 0 := by
  apply max_le_max
  · apply sub_le_sub_left
    rw [boxDist,le_max_iff,le_abs,le_abs]
    dsimp; rcases hh with h|h|h|h
    · exact .inl (.inl h)
    · left; right; linarith
    · exact .inr (.inl h)
    · right; right; linarith
  · exact le_rfl

end Test
end Broadcast.Plane
end
