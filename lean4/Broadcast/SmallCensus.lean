import Broadcast.ListedCount
/-! A set of actual broadcasting bases, rather than a count of
objects accepted by an external enumeration. -/
open Finset
namespace Broadcast.Grid.Index.SmallWinners

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 6000 in
theorem ninety_seven : ∑ t∈Icc 3 63, ∑ r∈Icc 3 t, (winners t r).card=97 := by
  decide +kernel

def sectioned {α : Type} [DecidableEq α] (s : Finset ℕ) (g : ℕ → Finset α) :=
  s.biUnion fun i => ({i} : Finset ℕ) ×ˢ g i

theorem section_card {α : Type} [DecidableEq α] (s : Finset ℕ) (g : ℕ → Finset α) :
    (sectioned s g).card=∑ i∈s, (g i).card := by
  have hd : Set.PairwiseDisjoint (s:Set ℕ) (fun i => ({i} : Finset ℕ) ×ˢ g i) := by
    intro i _ j _ h
    rw [Function.onFun,Finset.disjoint_left]
    exact fun x h₁ h₂ => h ((mem_singleton.mp (mem_product.mp h₁).1).symm.trans
      (mem_singleton.mp (mem_product.mp h₂).1))
  simp only [sectioned,card_biUnion hd,card_product,card_singleton,one_mul]

theorem section_mem {α : Type} [DecidableEq α] (s : Finset ℕ) (g : ℕ → Finset α) (i : ℕ) (a : α) :
    (i,a)∈sectioned s g ↔ i∈s ∧ a∈g i := by
  simp [sectioned]

def actual : Set (ℕ × ℕ × Tuple) := {x |
  let (t,r,p,q,z,w) := x
  3≤r ∧ r≤t ∧ t≤63 ∧ Normal p q z w ∧ p≤t ∧
    Covers t r (form p q z w) ∧ best t r≤H p q z w}

theorem actual_size : actual.Finite ∧ actual.ncard=97 := by
  let s := sectioned (Icc 3 63) fun t => sectioned (Icc 3 t) (winners t)
  have he : actual=↑s := by
    ext ⟨t,r,p,q,z,w⟩
    simp only [actual,Set.mem_ofPred_eq,mem_coe,s,section_mem,mem_Icc]
    constructor
    · rintro ⟨hr,ht,hs,h⟩
      exact ⟨⟨hr.trans ht,hs⟩,⟨hr,ht⟩,(mem_winners hr ht).mpr h⟩
    · rintro ⟨⟨_,hs⟩,⟨hr,ht⟩,h⟩
      exact ⟨hr,ht,hs,(mem_winners hr ht).mp h⟩
  rw [he,Set.ncard_coe_finset]
  exact ⟨s.finite_toSet,by simp only [s,section_card]; exact ninety_seven⟩

end Broadcast.Grid.Index.SmallWinners
