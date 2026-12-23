import Broadcast.Near

/-! §9. Axial accounts and extra off-axis receipts. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Shell
open Grid

theorem not_axis {p : Pt} {e : Dir} {b : Bool} {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (d : Dir) (z : ℤ) : loc p e b x y ≠ ax p d z := by
  have h (i : Bool) (t : ℤ) (ht : 0 < t) : sg i t ≠ 0 := by unfold sg; split <;> omega
  have := h e.2 x hx
  have := h b y hy
  unfold ax loc
  split_ifs <;> simp only [Ne,Prod.mk.injEq,sg_zero] <;> omega

namespace Spec
variable (a : Spec)

def ends (p : Pt) (e : Dir) : Finset Pt := {ax p e a.k, ax p e ((a.k:ℤ)-1)}

def earned (T : Set Pt) (p : Pt) (e : Dir) :=
  a.payment T (ax p e a.k) p + a.payment T (ax p e ((a.k:ℤ)-1)) p

def axial (T : Set Pt) (p : Pt) := ∑ e : Dir, a.earned T p e

theorem axes_only (p : Pt) : (Set.univ : Set Dir).PairwiseDisjoint (a.ends p) := by
  have := a.k_ge
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro z hz hz'
  simp only [ends,mem_insert,mem_singleton] at hz hz'
  rcases hz with h|h <;> rcases hz' with h'|h' <;>
    exact hij (ax_inj (by omega) (by omega) (h.symm.trans h')).1

theorem axis_sum (T : Set Pt) (p : Pt) :
    ∑ x ∈ univ.biUnion (a.ends p), a.payment T x p = a.axial T p := by
  rw [sum_biUnion (by simpa using a.axes_only p),axial]
  apply sum_congr rfl
  intro e _
  have := a.k_ge
  have hn : ax p e a.k ≠ ax p e ((a.k:ℤ)-1) :=
    fun h => by have := (ax_inj (by omega) (by omega) h).2; omega
  simp [ends,earned,hn]

theorem extra (T : Set Pt) (p : Pt) (s : Finset Pt)
    (hs : ∀ x ∈ s, ∀ e, x ∉ a.ends p e) :
    a.axial T p + ∑ x ∈ s, a.payment T x p ≤ a.credit T p := by
  have hd : Disjoint (univ.biUnion (a.ends p)) s := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨e,_,he⟩ := mem_biUnion.mp hx
    exact hs x hx' e he
  rw [← a.axis_sum,← sum_union hd]
  apply subset_credit

theorem axial_le (T : Set Pt) (p : Pt) : a.axial T p ≤ a.credit T p := by
  rw [← a.axis_sum]
  apply subset_credit

theorem sum_earned {s : Finset Dir} (T : Set Pt) (p : Pt) :
    ∑ e ∈ s, a.earned T p e ≤ a.axial T p :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)

def Major (T : Set Pt) (p : Pt) (e : Dir) := a.C p e ∈ T ∨ ∃ b, a.B p e b ∈ T
def Hit (T : Set Pt) (p : Pt) (e : Dir) := a.A p e ∈ T ∨ a.Major T p e

theorem farA (p : Pt) (e : Dir) : Grid.dist (a.A p e) p = a.D-1 := by
  rw [A,ax_norm]; have := a.D_ge; omega
theorem farB (p : Pt) (e : Dir) (b : Bool) : Grid.dist (a.B p e b) p = a.D-1 := by
  rw [B,loc_norm]; have := a.D_ge; omega
theorem farC (p : Pt) (e : Dir) : Grid.dist (a.C p e) p = a.D-2 := by
  rw [C,ax_norm]; have := a.D_ge; omega

theorem hit_positions {T : Set Pt} {p : Pt} {e : Dir} (h : a.Hit T p e) :
    ∃ q ∈ T, p ≠ q ∧ Grid.dist (ax p e a.k) q ≤ a.t-2 ∧
        Grid.dist (ax p e ((a.k:ℤ)-1)) q ≤ a.t-1 := by
  have := a.range
  have hd : a.D = 2*a.k+a.r-2 := rfl
  have ht : a.t = a.k+a.r-1 := rfl
  rcases h with h | h | ⟨b,h⟩
  · refine ⟨a.A p e,h,?_,?_,?_⟩
    · rw [Ne,eq_comm,← zero_iff,farA]; omega
    all_goals unfold A ax; rw [loc_dist]; omega
  · refine ⟨a.C p e,h,?_,?_,?_⟩
    · rw [Ne,eq_comm,← zero_iff,farC]; omega
    all_goals unfold C ax; rw [loc_dist]; omega
  · refine ⟨a.B p e b,h,?_,?_,?_⟩
    · rw [Ne,eq_comm,← zero_iff,farB]; omega
    all_goals unfold B; rw [ax_dist]; omega

theorem hit_pays {T : Set Pt} {p : Pt} (hp : p ∈ T) {e : Dir} (h : a.Hit T p e) :
    a.r ≤ a.earned T p e := by
  obtain ⟨q,hq,hn,h₁,h₂⟩ := a.hit_positions h
  obtain ⟨hk,_,_,hj,_,_⟩ := a.rates
  have h₃ := a.k_ge
  have h₄ := a.demands
  have m : a.tariff a.k (a.t-2) ≤ a.payment T (ax p e a.k) p :=
    a.payment_at hp hq hn (by rw [ax_norm]; omega) h₁
  have n : a.tariff (a.k-1) (a.t-1) ≤ a.payment T (ax p e ((a.k:ℤ)-1)) p :=
    a.payment_at hp hq hn (by rw [ax_norm]; omega) h₂
  unfold earned
  omega

end Spec
end Broadcast.Shell
end
