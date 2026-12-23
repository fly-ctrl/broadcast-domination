import Broadcast.Credit

/-! Pointwise lower estimates on payments. These depend on two
specified towers or on three contributors, never on an upper bound
for the total number of nearby towers. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Shell
open Grid

theorem symm (p q : Pt) : Grid.dist p q = Grid.dist q p := by
  unfold Grid.dist
  omega

theorem triangle (p q u : Pt) : Grid.dist p q ≤ Grid.dist p u + Grid.dist u q := by
  unfold Grid.dist
  omega

theorem zero_iff {p q : Pt} : Grid.dist p q = 0 ↔ p = q := by
  rw [Prod.ext_iff,Grid.dist]
  omega

namespace Spec
variable (a : Spec)

theorem val_le (x p : Pt) : a.val x p ≤ a.r := min_le_left _ _

theorem val_rad {x p : Pt} (hx : Grid.dist x p ≤ a.k) :
    a.val x p = if Grid.dist x p < a.k then a.r else a.r-1 := by
  have := a.demands
  unfold val capped power t
  split <;> omega

theorem supported {T : Set Pt} {x p : Pt} (h : 0 < a.payment T x p) :
    Grid.dist x p ≤ a.k ∧ p ∈ T := by
  have := a.demands
  unfold payment fee at h
  split at h
  next hp =>
    split at h
    · omega
    next hn =>
      unfold val capped power t at hn
      exact ⟨by omega,hp⟩
  · omega

theorem payment_pair {T : Set Pt} {p q : Pt} (hp : p ∈ T) (hq : q ∈ T)
    (hn : p ≠ q) (x : Pt) :
    pair a.r (a.val x p) (a.val x q) ≤ a.payment T x p := by
  by_cases ha : Grid.dist x p < a.t
  · by_cases hb : Grid.dist x q < a.t
    · have hi : ({p,q} : Finset Pt) ⊆ a.active T x := by
        intro z hz
        rw [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact a.mem_active.mpr ⟨ha,hp⟩
        · exact a.mem_active.mpr ⟨hb,hq⟩
      rw [payment,if_pos hp]
      apply fee_pair a.demands
      · simpa [hn] using card_le_card hi
      · have h := sum_le_sum_of_subset_of_nonneg (f := a.val x) hi (by intros; omega)
        simpa only [total,sum_insert (show p ∉ ({q} : Finset Pt) by simp [hn]),sum_singleton] using h
    · have he : a.val x q = 0 := by unfold val capped power; omega
      simp [he,pair]
  · have he : a.val x p = 0 := by unfold val capped power; omega
    have hl := a.demands
    unfold pair
    split_ifs <;> omega

theorem payment_at {T : Set Pt} {p q : Pt} (hp : p ∈ T) (hq : q ∈ T) (hn : p ≠ q)
    {x : Pt} {i j : ℕ} (hx : Grid.dist x p ≤ i) (hy : Grid.dist x q ≤ j) :
    pair a.r (min a.r (a.t-i)) (min a.r (a.t-j)) ≤ a.payment T x p :=
  le_trans (pair_mono a.demands (by unfold val capped power; omega)
    (by unfold val capped power; omega)) (a.payment_pair hp hq hn x)

theorem payment_full {T : Set Pt} {x p : Pt} (hp : p ∈ T) (hx : Grid.dist x p ≤ a.k)
    (hm : 3 ≤ (a.active T x).card) :
    a.payment T x p = 2*(a.val x p+2-a.r) := by
  have hv : a.r ≤ a.val x p+1 := by rw [a.val_rad hx]; split <;> omega
  simp [payment,hp,fee,not_lt.mpr hv,show ¬(a.active T x).card ≤ 1 by omega,
    show (a.active T x).card ≠ 2 by omega]

theorem triple {T : Set Pt} {x p q u : Pt} (hp : p ∈ T) (hq : q ∈ T) (hu : u ∈ T)
    (h₁ : p ≠ q) (h₂ : p ≠ u) (h₃ : q ≠ u)
    (hx : Grid.dist x p ≤ a.k) (hy : Grid.dist x q < a.t) (hz : Grid.dist x u < a.t) :
    a.payment T x p = 2*(a.val x p+2-a.r) := by
  have hs : ({p,q,u} : Finset Pt) ⊆ a.active T x := by
    intro z h
    rw [mem_insert,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact a.mem_active.mpr ⟨hx.trans_lt a.parameters.2.1,hp⟩
    · exact a.mem_active.mpr ⟨hy,hq⟩
    · exact a.mem_active.mpr ⟨hz,hu⟩
  apply a.payment_full hp hx
  simpa [h₁,h₂,h₃] using card_le_card hs

theorem subset_credit (T : Set Pt) (p : Pt) (s : Finset Pt) :
    ∑ x ∈ s, a.payment T x p ≤ a.credit T p := by
  apply total_le
  exact fun _ _ h => mem_diamond.mpr (a.supported h).1

end Spec
end Broadcast.Shell
end
