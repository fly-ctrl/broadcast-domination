import Broadcast.Matched
import Broadcast.GridGap
/-! §7. Cost per group of regular holes. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Long.Params

def allowance (a : Params) : ℤ := Grid.F a.r.toNat - a.D%2

theorem F_sandwich (a : Params) :
    (a.r/2)^2-1 ≤ (Grid.F a.r.toNat:ℤ) ∧ (Grid.F a.r.toNat:ℤ) ≤ (a.r/2)^2 := by
  have := a.hr
  rw [show a.r/2 = (↑(a.r.toNat/2):ℤ) by omega,← Nat.cast_pow]
  unfold Grid.F
  simp only
  split <;> omega

theorem allowance_nn (a : Params) : 0 ≤ a.allowance := by
  have := a.hr
  have := a.he
  by_cases hs : a.r ≤ 3
  · rcases (show a.r = 2 ∨ a.r = 3 by omega) with h|h
    · have : a.D%2 = 0 := by omega
      simp [allowance,h,this,Grid.F]
    · unfold allowance
      rw [h,show Grid.F (3:ℤ).toNat = 1 by decide]
      omega
  have hl := a.F_sandwich.1
  have hp : 4 ≤ (a.r/2)^2 := by nlinarith [show 2 ≤ a.r/2 by omega]
  unfold allowance
  omega

theorem F_upper (a : Params) : 4*(Grid.F a.r.toNat:ℤ) ≤ a.r^2 := by
  have := a.hr
  have ha := mul_self_le_mul_self (show 0 ≤ 2*(a.r/2) by omega) (show 2*(a.r/2) ≤ a.r by omega)
  linarith only [a.F_sandwich.2,ha]

theorem prod_bound (a : Params) {x y : ℤ} (h : 0 < x ∧ 0 < y ∧ x+y ≤ a.r)
    (hx : x%2 = a.D%2) (hy : y%2 = a.D%2) : x*y ≤ (Grid.F a.r.toNat:ℤ) := by
  have := a.he
  have ha := Grid.product_bound (by omega : x.toNat+y.toNat ≤ a.r.toNat) (by omega) (by omega)
  rwa [← Int.toNat_le, Int.toNat_mul (by omega) (by omega)]

theorem prod_relaxed (a : Params) {x y : ℤ} (h : 0 < x ∧ 0 < y ∧ x+y ≤ a.r) :
    x*y+1 ≤ a.allowance+2*a.r := by
  have hr := a.hr
  have hp := mul_self_le_mul_self (show 0 ≤ x+y by omega) h.2.2
  have hq := mul_self_le_mul_self (by omega : 0 ≤ a.r-1) (show a.r-1 ≤ 2*(a.r/2) by omega)
  unfold allowance
  linarith only [hp, hq, sq_nonneg (x-y), a.F_sandwich.1,hr,show a.D%2 ≤ 1 by omega]

namespace At
variable {a : Params} {S : Finset P} {p : P} {f : Frame} (h : a.At S p f)
include h

theorem room_cost (hS : ∀ q ∈ S, valid q) :
    area (a.room f) ≤ a.allowance + if a.Strong S f then 2*a.r else 0 := by
  split
  · have := h.bounds
    have hh := (rect_estimate
      (show f.w.1+(a.D+1)/2 ≤ f.e.1-a.D/2 by omega)
      (show f.s.2+(a.D+1)/2 ≤ f.n.2-a.D/2 by omega)).2
    rw [show f.e.1-a.D/2-(f.w.1+(a.D+1)/2) = a.width f by unfold width; omega,
        show f.n.2-a.D/2-(f.s.2+(a.D+1)/2) = a.height f by unfold height; omega] at hh
    exact hh.trans (a.prod_relaxed h.size)
  next hw =>
    obtain ⟨hx,hy,_⟩ := h.matched_parity hS hw
    rw [h.matched_area hS hw,add_zero,allowance]
    have := a.prod_bound h.size hx hy
    omega

end At
end Broadcast.Long.Params
end
