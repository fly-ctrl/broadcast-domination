import Broadcast.Strip

/-! Exact integer summation of the four half-open side strips. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Long

theorem ramp (lo t : ℤ) (h : lo ≤ t) :
    2*(∑ k ∈ Ico lo t, (t-k)) = (t-lo)*(t-lo+1) := by
  have he : (∑ k ∈ Ico lo t, (t-k)) = ∑ k ∈ Ico lo t, (k-lo+1) := by
    apply sum_bij' (fun k _ => lo+t-1-k) (fun k _ => lo+t-1-k)
    all_goals simp only [mem_Ico]; intros; omega
  rw [two_mul]
  conv => lhs; rhs; rw [he]
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ ∈ Ico lo t, (t-lo+1) := sum_congr rfl (fun _ _ => by omega)
    _ = _ := by rw [sum_const,nsmul_eq_mul,Int.card_Ico,Int.toNat_of_nonneg (by omega)]

namespace Params
variable (a : Params)

/-- The positive side contains a boundary excluded from the negative side. -/
def startAt (plus : Bool) : ℤ := if plus then (a.D+1)/2 else a.D/2+1
def sign (plus : Bool) (k : ℤ) := if plus then k else -k

def side (u : P × P) (i plus : Bool) : ℤ :=
  ∑ k ∈ Ico (a.startAt plus) a.t, if a.OnLine i (sign plus k) u then a.t-k else 0

def budget (plus : Bool) := ∑ k ∈ Ico (a.startAt plus) a.t, (a.t-k)

theorem budget_sum : 4*(a.budget true + a.budget false) ≤ a.r^2 := by
  have := a.he
  have := a.hr
  have he₁ : a.t-a.startAt true = a.r/2 := by simp [startAt]; omega
  have he₂ : a.t-a.startAt false = (a.r-1)/2 := by simp [startAt]; omega
  have h1 := ramp (a.startAt true) a.t (by omega)
  have h2 := ramp (a.startAt false) a.t (by omega)
  rw [he₁] at h1
  rw [he₂] at h2
  unfold budget
  rcases (show a.r = 2*(a.r/2) ∨ a.r = 2*(a.r/2)+1 by omega) with h|h
  · rw [show (a.r-1)/2 = a.r/2-1 by omega] at h2
    linarith only [h1,h2,congrArg (fun x : ℤ => x^2) h]
  · rw [show (a.r-1)/2 = a.r/2 by omega] at h2
    linarith only [h1,h2,congrArg (fun x : ℤ => x^2) h]

theorem side_nn (u : P × P) (i plus : Bool) : 0 ≤ a.side u i plus := by
  apply sum_nonneg
  intro k hk
  rw [mem_Ico] at hk
  split <;> omega

theorem side_at {u : P × P} {i plus : Bool} {k : ℤ}
    (h : a.OnLine i (sign plus k) u) (hk : a.startAt plus ≤ k) (ht : k < a.t) :
    a.t-k ≤ a.side u i plus := by
  unfold side
  have h' := single_le_sum (f := fun j => if a.OnLine i (sign plus j) u then a.t-j else 0)
    (s := Ico (a.startAt plus) a.t)
    (by intro j hj; rw [mem_Ico] at hj; split <;> omega) (mem_Ico.mpr ⟨hk,ht⟩)
  rwa [if_pos h] at h'

theorem axial_payment (u : P × P) (i : Bool)
    (h : ¬ (axis i u.1-a.D/2 ≤ axis i u.2 ∧ axis i u.2 < axis i u.1+(a.D+1)/2))
    (hs : 0 < a.sig u.2 u.1) :
    a.sig u.2 u.1 ≤ a.side u i true + a.side u i false := by
  have h1 := close_axis (a.sig_pos.mp hs) i
  have h2 := close_axis (a.sig_pos.mp hs) (!i)
  have h3 := a.sig_axis u.2 u.1 i
  rw [abs_le] at h1
  rw [abs_eq_max_neg] at h3
  by_cases hh : axis i u.2 < axis i u.1-a.D/2
  · apply le_add_of_nonneg_of_le (a.side_nn _ _ _)
    refine le_trans ?_ (a.side_at (k := axis i u.1-axis i u.2) ⟨?_,h2⟩ ?_ ?_)
    · omega
    · simp [sign]
    · simp [startAt]; omega
    · omega
  · apply le_add_of_le_of_nonneg _ (a.side_nn _ _ _)
    refine le_trans ?_ (a.side_at (k := axis i u.2-axis i u.1) ⟨?_,h2⟩ ?_ ?_)
    · omega
    · simp [sign]
    · simp [startAt]; omega
    · omega

theorem all_sides (u : P × P) (hv : valid u.2) (hout : u.2 ∉ core a.D u.1) :
    a.sig u.2 u.1 ≤ (a.side u false true+a.side u false false) +
                    (a.side u true true+a.side u true false) := by
  have h (i : Bool) := add_nonneg (a.side_nn u i true) (a.side_nn u i false)
  by_cases hs : 0 < a.sig u.2 u.1
  · rw [mem_core] at hout
    by_cases hx : u.1.1-a.D/2 ≤ u.2.1 ∧ u.2.1 < u.1.1+(a.D+1)/2
    · exact le_add_of_nonneg_of_le (h false)
        (a.axial_payment u true (fun hy => hout ⟨hx,hy,hv⟩) hs)
    · exact le_add_of_le_of_nonneg (a.axial_payment u false hx hs) (h true)
  · exact (le_of_not_gt hs).trans (add_nonneg (h _) (h _))

theorem side_sum {T Z : Finset P} {M : ℤ} (i plus : Bool)
    (h : ∀ k, 2*((a.line T Z i k).card : ℤ) ≤ M) :
    2 * (∑ u ∈ T ×ˢ Z, a.side u i plus) ≤ M*a.budget plus := by
  unfold side budget
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_le_sum
  intro k hk
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _) (by rw [mem_Ico] at hk; omega)

theorem strips {T Z : Finset P} {M : ℤ} (hm : 0 ≤ M)
    (hz : ∀ p ∈ Z, valid p) (ho : ∀ q ∈ T, ∀ p ∈ Z, p ∉ core a.D q)
    (h : ∀ i k, 2*((a.line T Z i k).card : ℤ) ≤ M) :
    4*(∑ q ∈ T, ∑ p ∈ Z, a.sig p q) ≤ M*a.r^2 := by
  have h0 : (∑ u ∈ T ×ˢ Z, a.sig u.2 u.1) ≤
      ∑ u ∈ T ×ˢ Z, ((a.side u false true+a.side u false false) +
        (a.side u true true+a.side u true false)) := by
    apply sum_le_sum
    intro u hu
    obtain ⟨ht,hz'⟩ := mem_product.mp hu
    exact a.all_sides u (hz _ hz') (ho _ ht _ hz')
  rw [sum_product,sum_add_distrib,sum_add_distrib,sum_add_distrib] at h0
  have h' (i j : Bool) := a.side_sum i j (h i)
  linarith only [h0,h' true true,h' true false,h' false true,h' false false,
    mul_le_mul_of_nonneg_left a.budget_sum hm]

end Params
end Broadcast.Long
end
