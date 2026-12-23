import Broadcast.Parity

/-! §5. Finite union bookkeeping, and separation from a tower with a
small overlap budget. No boundary corrections or periodicity are required. -/

open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Long

structure Params where
  t : ℤ
  r : ℤ
  D : ℤ
  hr : 2 ≤ r
  he : D = 2*t-r
  hd : 80*r ≤ D

namespace Params
variable (a : Params)

theorem pos : 0 < a.D := by have := a.hr; have := a.hd; omega
theorem tpos : 0 < a.t := by have := a.pos; have := a.hr; have := a.he; omega
def W := a.D/2 + 14*a.r

def close (k : ℤ) (x y : P) := |x.1-y.1| ≤ k ∧ |x.2-y.2| ≤ k

theorem close_symm {k : ℤ} {x y : P} (h : close k x y) : close k y x := by
  simpa [close,abs_sub_comm y.1 x.1,abs_sub_comm y.2 x.2] using h

theorem close_iff {k : ℤ} {x y : P} : close k x y ↔
    (-k ≤ x.1-y.1 ∧ x.1-y.1 ≤ k) ∧ (-k ≤ x.2-y.2 ∧ x.2-y.2 ≤ k) := by
  simp only [close,abs_le]

def sig (p q : P) : ℤ := max (a.t-max |p.1-q.1| |p.2-q.2|) 0

theorem sig_nn (p q : P) : 0 ≤ a.sig p q := le_max_right _ _

theorem sig_pos {p q : P} : 0 < a.sig p q ↔ close (a.t-1) p q := by
  unfold sig close
  omega

def Supply (S : Finset P) (x : P) := a.r ≤ ∑ q ∈ S, a.sig x q
def Tested (S : Finset P) (p : P) :=
  ∀ x, valid x → close (14*a.r) x p → a.Supply S x

def Hole (S : Finset P) (p : P) := ∀ q ∈ S, p ∉ core a.D q

open scoped Classical in
def holes (V S : Finset P) := V.filter (a.Hole S)

@[simp] theorem mem_holes {V S : Finset P} {p : P} :
    p ∈ a.holes V S ↔ p ∈ V ∧ a.Hole S p := mem_filter

def Shared (S : Finset P) (q p : P) := ∃ z ∈ S, z ≠ q ∧ p ∈ core a.D z

open scoped Classical in
def loss (S : Finset P) (q : P) : ℤ :=
  area ((core a.D q).filter (a.Shared S q))

theorem loss_nn (S : Finset P) (q : P) : 0 ≤ a.loss S q := by
  unfold loss area
  positivity

theorem overlap {S : Finset P} {p q : P} (hq : q ∈ S) (hne : p ≠ q)
    (hx : |p.1-q.1| ≤ a.D) (hy : |p.2-q.2| ≤ a.D) :
    (a.D-|p.1-q.1|)*(a.D-|p.2-q.2|)-1 ≤ a.loss S p := by
  apply (core_inter p q hx hy).trans
  exact area_mono fun x h => mem_filter.mpr
    ⟨(mem_inter.mp h).1,q,hq,Ne.symm hne,(mem_inter.mp h).2⟩

open scoped Classical in
def weight (S : Finset P) (q p : P) : ℤ :=
  if p ∈ core a.D q then (if a.Shared S q p then 1 else 2) else 0

theorem weight_nn (S : Finset P) (q p : P) : 0 ≤ a.weight S q p := by
  unfold weight
  split_ifs <;> omega

theorem weight_cover (S : Finset P) (p : P) (h : ¬ a.Hole S p) :
    2 ≤ ∑ q ∈ S, a.weight S q p := by
  classical
  unfold Hole at h
  push Not at h
  obtain ⟨q,hq,hp⟩ := h
  by_cases h' : a.Shared S q p
  · obtain ⟨z,hz,hne,hz'⟩ := h'
    have hi : ({q,z} : Finset P) ⊆ S := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl <;> assumption
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hi (fun i _ _ => a.weight_nn _ _ _))
    rw [sum_insert (by simp [Ne.symm hne]),sum_singleton]
    unfold weight
    rw [if_pos hp,if_pos hz']
    split_ifs <;> omega
  · apply le_trans _ (single_le_sum (f := fun q => a.weight S q p)
      (fun _ _ => a.weight_nn _ _ _) hq)
    simp [weight,hp,h']

theorem weight_bound (V S : Finset P) {q : P} (hq : valid q) :
    2*(∑ p ∈ V, a.weight S q p) + a.loss S q ≤ 2*(a.D^2+a.D%2) := by
  classical
  let C := core a.D q
  have h : ∑ p ∈ V, a.weight S q p ≤ ∑ p ∈ C, a.weight S q p := by
    calc
      _ = ∑ p ∈ V ∩ C, a.weight S q p := by
        symm
        exact sum_subset inter_subset_left (by
          intro p hp h
          have hn : p ∉ core a.D q := fun hh => h (mem_inter.mpr ⟨hp,hh⟩)
          simp [weight,hn])
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros; apply weight_nn)
  have he : (∑ p ∈ C, a.weight S q p) + ((C.filter (a.Shared S q)).card:ℤ) = area C := by
    rw [← sum_boole (a.Shared S q) C, ← sum_add_distrib, area]
    calc
      _ = ∑ _p ∈ C, (2:ℤ) := by
        apply sum_congr rfl
        intro p hp
        unfold weight
        rw [if_pos hp]
        split_ifs <;> omega
      _ = _ := by simp [mul_comm]
  rw [← core_area a.pos.le hq]
  unfold loss area
  dsimp [C,area] at h he
  omega

theorem union_bound (V S : Finset P) (hS : ∀ q ∈ S, valid q) :
    2 * area V + (∑ q ∈ S, a.loss S q) ≤
      2 * (S.card*(a.D^2+a.D%2) + area (a.holes V S)) := by
  classical
  have h : (∑ p ∈ V, (2:ℤ)) ≤ (∑ p ∈ V, ∑ q ∈ S, a.weight S q p) +
      ∑ p ∈ V, if a.Hole S p then (2:ℤ) else 0 := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p _
    split
    · exact le_add_of_nonneg_left (sum_nonneg (by intros; apply weight_nn))
    next hp => simpa using a.weight_cover S p hp
  have h' := sum_le_sum (s := S) fun q hq => a.weight_bound V S (hS q hq)
  rw [sum_comm (s := V) (t := S),← sum_filter,sum_const,sum_const] at h
  rw [sum_add_distrib,← mul_sum,sum_const] at h'
  simp only [nsmul_eq_mul] at h h'
  unfold area holes
  linarith

end Params
end Broadcast.Long
end
