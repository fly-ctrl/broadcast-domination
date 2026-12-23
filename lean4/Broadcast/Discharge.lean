import Broadcast.Payments
import Broadcast.Periods
/-! Keep the nonnegative loss at each tower as well as the global
inequality. A defect costs at least one integer unit. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid

structure Discharge (t r K W : ℕ) (valid : Config → Prop) where
  D : Finset Pt
  complete : ∀ d, 0 < power t 0 d → d ∈ D
  base : List Bill
  flow : List Bill
  receiver : ∀ X, r ≤ localSig t D X → K ≤ paid base X
  tower : ∀ X, Supplied t r D X →
    got base X + paid flow X ≤ (if X 0 then W else 0) + got flow X
  tight : ∀ X, Supplied t r D X → X 0=true →
    got base X + paid flow X = W + got flow X → valid X

variable {t r K W n : ℕ} {T : Set Pt} {valid : Config → Prop}

def AtStar (T : Set Pt) (g : Config → Prop) (p : Pt) := g (view (indicator T) p)
def defects (T : Set Pt) (g : Config → Prop) := {p | p ∈ T ∧ ¬AtStar T g p}

theorem repeats_defects (g : Config → Prop) (h : Repeats n T) :
    Repeats n (defects T g) := by
  intro p
  simp only [defects,Set.mem_ofPred_eq,AtStar,h p,period_view h]

namespace Discharge
variable (a : Discharge t r K W valid)
include a

theorem quantitative (hn : 0<n) (ht : Repeats n T) (hc : Covers t r T) :
    (box n).card*K + (sites (defects T valid) n).card ≤ (sites T n).card*W := by
  let V := view (indicator T)
  let bad (p : Pt) : ℕ := if p ∈ defects T valid then 1 else 0
  have he : (sites (defects T valid) n).card = ∑ p ∈ box n, bad p := by
    simp [bad,sites]
  have hl : (box n).card*K ≤ ∑ p ∈ box n, paid a.base (V p) := by
    rw [← sum_const_nat (s:=box n) (f:=fun _ => K) (fun _ _ => rfl)]
    exact sum_le_sum fun p _ => a.receiver _ (supply hc a.complete p)
  have hh : ∑ p ∈ box n, (got a.base (V p) + paid a.flow (V p) + bad p) ≤
      ∑ p ∈ box n, ((if V p 0 then W else 0) + got a.flow (V p)) := by
    apply sum_le_sum
    intro p _
    have hs := supplied_at hc a.complete p
    have hu := a.tower _ hs
    unfold bad
    split
    next hp =>
      have hx : V p 0 = true := by simpa [V,view] using hp.1
      unfold V at *
      rw [if_pos hx] at hu ⊢
      exact Nat.succ_le_of_lt (lt_of_le_of_ne hu fun ha => hp.2 (a.tight _ hs hx ha))
    · exact hu
  have hw : (∑ p ∈ box n, if V p 0 then W else 0) = (sites T n).card*W := by
    rw [← sum_filter,sum_const_nat (m:=W) (fun _ _ => rfl)]
    congr 2
    ext p
    simp [V,view]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,hw] at hh
  unfold V at hh hl
  rw [← paid_eq_got hn ht a.base,← paid_eq_got hn ht a.flow] at hh
  rw [he]; omega

theorem perfect (hp : DoublyPeriodic T) (hc : Covers t r T)
    (hh : density T * W = K) : ∀ p ∈ T, AtStar T valid p := by
  obtain ⟨n,hn,hu⟩ := hp.square
  have him := a.quantitative hn hu hc
  have hpos : (0:ℝ)<(box n).card := by rw [box_card]; positivity
  rw [density_period hn hu,div_mul_eq_mul_div,div_eq_iff hpos.ne',mul_comm (K:ℝ)] at hh
  have he : (sites T n).card*W = (box n).card*K := by exact_mod_cast hh
  have hz : (sites (defects T valid) n).card = 0 := by omega
  intro p hp
  by_contra hx
  have hm : wrap n p ∈ sites (defects T valid) n :=
    mem_sites.mpr ⟨wrap_mem hn p,(repeats_defects valid hu p).mpr ⟨hp,hx⟩⟩
  rw [card_eq_zero.mp hz] at hm
  exact notMem_empty _ hm

end Discharge
end Broadcast.Grid
end
