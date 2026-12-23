import Broadcast.Mass
import Broadcast.Period
/-! §§8–11. All payments are doubled to keep them integral.
The argument in these files is for the two infinite ranges t ≥ 5. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Shell
open Grid

structure Spec where
  k : ℕ
  r : ℕ
  range : (r = 3 ∧ 3 ≤ k) ∨ (r = 4 ∧ 2 ≤ k)

def pair (r a b : ℕ) : ℕ :=
  if a+1 < r ∨ b = 0 then 0 else
  if b = 1 then 2*(a+1-r) else 2*a-r

def fee (r m a S : ℕ) : ℕ :=
  if a+1 < r ∨ m ≤ 1 then 0 else
  if m = 2 then pair r a (S-a) else 2*(a+2-r)

theorem pair_mono {r a b a' b' : ℕ} (hr : r = 3 ∨ r = 4)
    (ha : a ≤ a') (hb : b ≤ b') : pair r a b ≤ pair r a' b' := by
  unfold pair
  split_ifs <;> omega

theorem fee_pair {r m a b S : ℕ} (hr : r = 3 ∨ r = 4)
    (hm : 2 ≤ m) (hs : a+b ≤ S) : pair r a b ≤ fee r m a S := by
  unfold fee
  split
  next he => unfold pair; split_ifs <;> omega
  split
  · exact pair_mono hr le_rfl (by omega)
  · unfold pair; split_ifs <;> omega

theorem fees {α : Type*} (s : Finset α) (v : α → ℕ) {r : ℕ}
    (hr : r = 3 ∨ r = 4) (hv : ∀ q ∈ s, 0 < v q) (hs : r ≤ ∑ q ∈ s, v q) :
    2*r + (∑ q ∈ s, fee r s.card (v q) (∑ u ∈ s, v u)) ≤ 2*(∑ q ∈ s, v q) := by
  by_cases h1 : s.card ≤ 1
  · simp [fee,h1]; omega
  by_cases h2 : s.card = 2
  · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h2
    have hx := hv x (by simp)
    have hy := hv y (by simp)
    simp only [h2, sum_insert (show x ∉ ({y} : Finset α) by simp [hxy]), sum_singleton] at hs ⊢
    unfold fee pair
    split_ifs <;> omega
  by_cases hel : ∃ q ∈ s, r ≤ v q + 1
  · obtain ⟨p,hp,he⟩ := hel
    have h : ∀ q ∈ s, fee r s.card (v q) (∑ u ∈ s, v u) + (2 + if q = p then 2*(r-3) else 0)
        ≤ 2*v q := by
      intro q hq
      have := hv q hq
      by_cases h : q = p
      · subst q
        unfold fee
        split_ifs <;> omega
      · unfold fee
        split_ifs <;> omega
    have hh := sum_le_sum h
    simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq',if_pos hp,← mul_sum] at hh
    omega
  · push Not at hel
    have h : (∑ q ∈ s, fee r s.card (v q) (∑ u ∈ s, v u)) = 0 :=
      sum_eq_zero fun q hq => if_pos (Or.inl (hel q hq))
    omega

namespace Spec
variable (a : Spec)
def t := a.k+a.r-1
def D := 2*a.k+a.r-2
theorem demands : a.r = 3 ∨ a.r = 4 := by have := a.range; omega
theorem k_ge : 2 ≤ a.k := by have := a.range; omega
theorem t_ge : 5 ≤ a.t := by have := a.range; unfold t; omega
theorem D_ge : 6 ≤ a.D := by have := a.range; unfold D; omega
theorem parameters : a.r ≤ a.t ∧ a.k < a.t ∧ a.t < a.D ∧ a.D = 2*a.t-a.r := by
  have := a.range
  unfold t D
  omega

def active (T : Set Pt) (x : Pt) := (diamond x (a.t-1)).filter (· ∈ T)
def val (x p : Pt) := capped a.t a.r x p
def total (T : Set Pt) (x : Pt) := ∑ p ∈ a.active T x, a.val x p

def payment (T : Set Pt) (x p : Pt) :=
  if p ∈ T then fee a.r (a.active T x).card (a.val x p) (a.total T x) else 0

def credit (T : Set Pt) (p : Pt) := ∑ x ∈ diamond p a.k, a.payment T x p

@[simp] theorem mem_active {T : Set Pt} {x p : Pt} :
    p ∈ a.active T x ↔ Grid.dist x p < a.t ∧ p ∈ T := by
  have := a.t_ge
  simp only [active,mem_filter,mem_diamond]
  unfold Grid.dist
  apply and_congr_left'
  omega

theorem positive {x p : Pt} : 0 < a.val x p ↔ Grid.dist x p < a.t := by
  have := a.demands
  unfold val capped power
  omega

theorem enough {T : Set Pt} (hc : Covers a.t a.r T) (x : Pt) :
    a.r ≤ a.total T x := by
  obtain ⟨s,hs,hc⟩ := hc x
  refine (total_capped hc (Or.inl le_rfl)).trans (total_le ?_)
  intro p hp ht
  exact a.mem_active.mpr ⟨a.positive.mp ht,hs p hp⟩

theorem local_balance {T : Set Pt} (hc : Covers a.t a.r T) (x : Pt) :
    2*a.r + ∑ p ∈ a.active T x, a.payment T x p ≤ 2*a.total T x := by
  have hh := fees (a.active T x) (a.val x) a.demands
    (fun _ hp => a.positive.mpr (a.mem_active.mp hp).1) (a.enough hc x)
  refine le_trans (le_of_eq (congrArg (2*a.r + ·) (sum_congr rfl ?_))) hh
  intro p hp
  simp only [payment,if_pos (a.mem_active.mp hp).2,total]

end Spec
end Broadcast.Shell
end
