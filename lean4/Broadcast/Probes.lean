import Broadcast.Normalize
/-! Grid receiver tests, indexed by the two basis coefficients.
Every positive term must be included for a necessary test. -/
open Finset
namespace Broadcast.Grid.Index

def step (p q z w : ℤ) (v : Pt) := v.1 • U p q + v.2 • V z w
def center (p q z w : ℤ) (v : Pt) : Pt := (v.1*p-v.2*z,v.1*q+v.2*w)
def beam (t : ℤ) (x y a b : ℤ) : ℤ := max 0 (t-max (x-a).natAbs (y-b).natAbs)
def light (t p q z w x y : ℤ) (v : Pt) : ℤ :=
  beam t x y (v.1*p-v.2*z) (v.1*q+v.2*w)

variable {p q z w x y i j : ℤ} {t r : ℕ}

theorem beam_eq (t x y a b : ℤ) :
    beam t x y a b = max 0 (t-max |x-a| |y-b|) := by simp [beam]

theorem beam_nonneg (t x y a b : ℤ) : 0 ≤ beam t x y a b := le_max_left ..
theorem light_nonneg (t p q z w x y : ℤ) (k : Pt) : 0 ≤ light t p q z w x y k := le_max_left ..

theorem step_mem (p q z w : ℤ) (v : Pt) : step p q z w v ∈ form p q z w :=
  ⟨v.1,v.2,by rw [zero_add]; rfl⟩

theorem map_step (h : Parity p q z w) (v : Pt) : twist (step p q z w v) = center p q z w v := by
  have h₁ := h.left
  have h₂ := h.right
  rw [twist,Prod.mk.injEq] at h₁ h₂
  ext <;> simp [twist,step,center,zsmul_eq_mul]
  · linear_combination v.1*h₁.1 + v.2*h₂.1
  · linear_combination v.1*h₁.2 + v.2*h₂.2

theorem step_inj (h : Parity p q z w) (hh : H p q z w ≠ 0) : Function.Injective (step p q z w) := by
  intro a b he
  have ha := congrArg twist he
  rw [map_step h,map_step h,center,center,Prod.mk.injEq] at ha
  apply Prod.ext <;> apply mul_left_cancel₀ hh <;> unfold H
  · linear_combination w*ha.1 + z*ha.2
  · linear_combination p*ha.2 - q*ha.1

theorem as_light (h : Parity p q z w) (u v : Pt) :
    (power t u (step p q z w v):ℤ) = light t p q z w (twist u).1 (twist u).2 v := by
  have hh := twist_dist u (step p q z w v)
  rw [map_step h,center] at hh
  rw [light,beam_eq,hh,power]
  omega

theorem served (h : Parity p q z w) (hh : 0 < H p q z w) :
    Covers t r (form p q z w) ↔
    ∀ x y : ℤ, x%2=y%2 → ∃ s : Finset Pt, (r:ℤ) ≤ ∑ v ∈ s, light t p q z w x y v := by
  have hi := step_inj h hh.ne'
  constructor
  · intro hc x y he
    obtain ⟨u,hu⟩ := exists_twist (z:=(x,y)) he
    obtain ⟨s,hs,ha⟩ := hc u
    refine ⟨s.preimage _ hi.injOn,?_⟩
    have ht : ∀ a ∈ s, a ∈ Set.range (step p q z w) := by
      intro a h'
      obtain ⟨i,j,rfl⟩ := hs a h'
      exact ⟨(i,j),by rw [zero_add]; rfl⟩
    have hsum := sum_preimage (step p q z w) s hi.injOn (power t u)
      (fun a ha hna => False.elim (hna (ht a ha)))
    rw [← hsum] at ha
    have ha' := Int.ofNat_le.mpr ha
    simpa only [Nat.cast_sum,as_light h,hu] using ha'
  · intro hc u
    obtain ⟨s,hs⟩ := hc _ _ (valid_twist u)
    refine ⟨s.image (step p q z w),?_,?_⟩
    · rintro x hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      exact step_mem ..
    · rw [sum_image hi.injOn]
      apply Int.ofNat_le.mp
      simpa only [Nat.cast_sum,as_light h]

structure Case (t r : ℕ) (p q z w : ℤ) : Prop extends Range t r, Normal p q z w where
  hc : Covers t r (form p q z w)

structure Hit (t p q z w x y i j : ℤ) : Prop where
  xl : x-t < i*p-j*z
  xu : i*p-j*z < x+t
  yl : y-t < i*q+j*w
  yu : i*q+j*w < y+t

theorem hit_of_pos (ht : 0 < light t p q z w x y (i,j)) : Hit t p q z w x y i j := by
  simp only [light,beam] at ht
  constructor <;> omega

theorem Case.test (h : Case t r p q z w) (s : Finset Pt) (hxy : x%2=y%2)
    (hh : ∀ a b, Hit t p q z w x y a b → (a,b) ∈ s) :
    (r:ℤ) ≤ ∑ v ∈ s, light t p q z w x y v := by
  obtain ⟨S,hS⟩ := (served h.toParity h.toNormal.pos).mp h.hc x y hxy
  rw [← sum_filter_ne_zero] at hS
  apply hS.trans
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => light_nonneg ..)
  rintro ⟨a,b⟩ hu
  exact hh a b (hit_of_pos (lt_of_le_of_ne (light_nonneg ..) (mem_filter.mp hu).2.symm))

end Broadcast.Grid.Index
