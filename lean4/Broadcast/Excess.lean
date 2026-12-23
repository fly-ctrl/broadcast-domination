import Broadcast.Accounts
/-! §11. Sum the receiver and tower budgets over one period.
Retain the equality implications separately. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Shell.Spec
open Grid
variable (a : Spec) {T : Set Pt} {n : ℕ}

def spent (T : Set Pt) (x : Pt) := ∑ p ∈ a.active T x, a.payment T x p

theorem payment_zero {T : Set Pt} {p x : Pt}
    (h : ¬ (Grid.dist x p ≤ a.k ∧ p ∈ T)) : a.payment T x p = 0 :=
  Nat.eq_zero_of_not_pos (fun h' => h (a.supported h'))

theorem spent_all (T : Set Pt) (x : Pt) :
    a.spent T x = ∑ p ∈ diamond x a.k, a.payment T x p := by
  apply le_antisymm
  · apply total_le
    intro p _ hp
    rw [mem_diamond,symm p x]
    exact (a.supported hp).1
  · apply total_le
    intro p _ hp
    exact a.mem_active.mpr ⟨(a.supported hp).1.trans_lt a.parameters.2.1,(a.supported hp).2⟩

theorem spent_agree {p q : Pt} (h : Agree T p q) : a.spent T p = a.spent T q := by
  rw [spent_all,spent_all,offset_sum _ p,offset_sum _ q]
  exact sum_congr rfl fun d _ => by simpa using a.agree_pay h 0 d

theorem transfer (hn : 0 < n) (ht : Repeats n T) :
    ∑ x ∈ box n, a.spent T x = ∑ p ∈ box n, a.credit T p := by
  simp_rw [spent_all,credit]
  exact transport hn ht _ (a.payment T) (fun p q h d => by simpa using a.agree_pay h 0 d)

theorem mass_bound (hn : 0 < n) (ht : Repeats n T) :
    ∑ x ∈ box n, a.total T x ≤ (sites T n).card * mass a.t a.r := by
  let f (x p : Pt) := if p ∈ T then a.val x p else 0
  have hh (p q : Pt) (h : Agree T p q) (d : Pt) : f p (p+d) = f q (q+d) := by
    simp [f,h d,val,capped,power,symm p (p+d),symm q (q+d),dist_offset]
  unfold total active
  simp_rw [sum_filter]
  rw [transport hn ht _ f hh,← tower_const]
  apply sum_le_sum
  intro p _
  by_cases hp : p ∈ T
  · simpa only [f,hp,if_true,val] using mass_sum a.parameters.1 (diamond p (a.t-1)) p
  · simp [f,hp]

def Perfect (T : Set Pt) :=
  (∀ p, a.credit T p ≤ 8) ∧ (∀ x, 2*a.r + a.spent T x = 2*a.total T x)

theorem balance (hn : 0 < n) (ht : Repeats n T) (hc : Covers a.t a.r T) :
    (box n).card * a.r + (sites T n).card * 4 ≤ (sites T n).card * mass a.t a.r ∧
    ((box n).card * a.r + (sites T n).card * 4 = (sites T n).card * mass a.t a.r →
      a.Perfect T) := by
  have hle (x : Pt) : 2*a.r + a.spent T x ≤ 2*a.total T x := a.local_balance hc x
  have hs := sum_le_sum (s := box n) (fun x _ => hle x)
  have h₁ : ∑ x ∈ box n, (2*a.r + a.spent T x) =
      (box n).card*(2*a.r) + ∑ p ∈ box n, a.credit T p := by
    rw [sum_add_distrib,sum_const_nat (m := 2*a.r) (fun _ _ => rfl),a.transfer hn ht]
  have h₂ : ∑ x ∈ box n, 2*a.total T x = 2 * ∑ x ∈ box n, a.total T x := (mul_sum ..).symm
  have hm := a.mass_bound hn ht
  obtain ⟨ha,hb⟩ := a.average hn ht hc
  rw [h₁,h₂] at hs
  constructor
  · linarith only [ha,hm,hs]
  intro he
  refine ⟨hb (by linarith only [he,ha,hm,hs]),?_⟩
  apply eq_of_pointwise hn ht _ _ hle
  · intro p q h; rw [a.spent_agree h]
  · intro p q h; rw [a.agree_total h]
  · rw [h₁,h₂]
    linarith only [he,ha,hm,hs]

end Broadcast.Shell.Spec
end
