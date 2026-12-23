import Broadcast.Rectangle
import Broadcast.DemandTwo
/-! Demand two. A stack of rows of side D works for every
integral row shift that respects the checkerboard. -/
open Finset
namespace Broadcast.Grid.Index
variable {t : ℕ} {p q z w u : ℤ}

theorem near_row (h : Range t 2) (x : ℤ) :
    ∃ i : ℤ, (x-i*D t 2).natAbs ≤ t-1 ∧
      ((x-i*D t 2).natAbs = t-1 →
        ∃ j, i≠j ∧ (x-j*D t 2).natAbs ≤ t-1) := by
  obtain ⟨i,hi⟩ := round_half x h.dpos
  rw [abs_le] at hi
  have he : D t 2=2*(t:ℤ)-2 := by unfold D; norm_num
  refine ⟨i,by omega,?_⟩
  intro hx
  rcases le_total (i*D t 2) x with hs|hs
  · exact ⟨i+1,by omega,by rw [add_mul,one_mul]; omega⟩
  · exact ⟨i-1,by omega,by rw [sub_mul,one_mul]; omega⟩

theorem enough (x y : ℤ) (a b k : ℕ) (ha : x.natAbs ≤ a) (hb : y.natAbs ≤ a)
    (hk : a+k ≤ b) : (k:ℤ) ≤ max 0 ((b:ℤ) - max x.natAbs y.natAbs) := by
  apply le_trans _ (le_max_right ..)
  have hm := max_le ha hb
  exact le_sub_iff_add_le.mpr (by exact_mod_cast (show k+max x.natAbs y.natAbs ≤ b by omega))

theorem tighten {a b : ℕ} (h : a ≤ b-1) (hn : a ≠ b-1) : a ≤ b-2 := by omega

theorem rows (h : Range t 2) (x y u : ℤ) :
    ∃ s : Finset Pt, 2 ≤ ∑ v ∈ s, light t (D t 2) 0 u (D t 2) x y v := by
  have ht := h.lower
  have h₁ : t-1+1 ≤ t := by omega
  have h₂ : t-2+2 ≤ t := by omega
  obtain ⟨j,hj,hj'⟩ := near_row h y
  obtain ⟨i,hi,hi'⟩ := near_row h (x+j*u)
  have hh (a b : ℤ) (ha : (x+b*u-a*D t 2).natAbs ≤ t-1)
      (hb : (y-b*D t 2).natAbs ≤ t-1) :
      1 ≤ light t (D t 2) 0 u (D t 2) x y (a,b) := by
    simp only [light,beam,mul_zero,zero_add]
    rw [show x-(a*D t 2-b*u)=x+b*u-a*D t 2 by ring]
    exact enough _ _ _ _ 1 ha hb h₁
  have hu := hh i j hi hj
  by_cases hy : (y-j*D t 2).natAbs = t-1
  · obtain ⟨k,hk,hk'⟩ := hj' hy
    obtain ⟨l,hl,_⟩ := near_row h (x+k*u)
    refine ⟨{(i,j),(l,k)},?_⟩
    rw [sum_insert (by simp [hk]),sum_singleton]
    have := hh l k hl hk'; omega
  by_cases hx : (x+j*u-i*D t 2).natAbs = t-1
  · obtain ⟨k,hk,hk'⟩ := hi' hx
    refine ⟨{(i,j),(k,j)},?_⟩
    rw [sum_insert (by simp [hk]),sum_singleton]
    have := hh k j hk' hj; omega
  refine ⟨{(i,j)},?_⟩
  simp only [sum_singleton,light,beam,mul_zero,zero_add]
  rw [show x-(i*D t 2-j*u)=x+j*u-i*D t 2 by ring]
  exact enough _ _ (t-2) t 2 (tighten hi hx) (tighten hj hy) h₂

theorem rolled (h : Range t 2) (hn : Normal p q z w) (hx : p=D t 2)
    (hy : w=D t 2) (hh : q*z=0) : Covers t 2 (form p q z w) := by
  apply (served hn.toParity hn.pos).mpr
  subst p w
  intro x y _
  norm_num
  rcases mul_eq_zero.mp hh with hq|hz
  · subst q; exact rows h x y z
  subst z
  obtain ⟨s,hs⟩ := rows h y x (-q)
  refine ⟨s.image Prod.swap,?_⟩
  rw [sum_image (by intro _ _ _ _ he; simpa using congrArg Prod.swap he)]
  apply hs.trans_eq
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  simp [light,beam,add_comm,max_comm]

end Broadcast.Grid.Index
