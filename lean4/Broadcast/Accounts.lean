import Broadcast.Transport
/-! Periodic cancellation of requests and local charge balance. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Shell.Spec
open Grid
variable (a : Spec) {T : Set Pt} {p q : Pt}

def sent (T : Set Pt) (p : Pt) := if a.Rich T p then (a.clients T p).card else 0
def received (T : Set Pt) (p : Pt) := if a.Weak T p then (a.donors T p).card else 0

theorem agree_total (h : Agree T p q) : a.total T p = a.total T q := by
  unfold total active
  rw [sum_filter,sum_filter,offset_sum _ p,offset_sum _ q]
  apply sum_congr rfl
  intro d _
  simp [h d,val,capped,power,symm p (p+d),symm q (q+d),dist_offset]

theorem agree_pay (h : Agree T p q) (d z : Pt) :
    a.payment T (p+d) (p+z) = a.payment T (q+d) (q+z) := by
  have hc : (a.active T (p+d)).card = (a.active T (q+d)).card :=
    agree_card (h.shift d) _ (· ∈ T) (fun _ _ h => h.mem)
  simp only [payment,h z,hc,a.agree_total (h.shift d),val,capped,power,dist_shift]

theorem agree_credit (h : Agree T p q) : a.credit T p = a.credit T q := by
  rw [credit,credit,offset_sum _ p,offset_sum _ q]
  exact sum_congr rfl fun d _ => by simpa using a.agree_pay h d 0

theorem agree_weak (h : Agree T p q) : a.Weak T p ↔ a.Weak T q := by
  rw [Weak,Weak,h.mem,a.agree_credit h]

theorem agree_partner (h : Agree T p q) :
    (∃ z ∈ T, Grid.dist z p = 4) ↔ ∃ z ∈ T, Grid.dist z q = 4 := by
  have hh (x : Pt) : (∃ z ∈ T, Grid.dist z x = 4) ↔ ∃ d, x+d ∈ T ∧ Grid.dist d 0 = 4 := by
    constructor
    · rintro ⟨z,hz,hd⟩
      exact ⟨z-x,by simpa,by simpa [Grid.dist] using hd⟩
    · rintro ⟨d,hd,h⟩
      exact ⟨_,hd,(dist_offset _ _).trans h⟩
  rw [hh p,hh q]
  exact exists_congr fun d => and_congr_left' (h d)

theorem agree_rich (h : Agree T p q) : a.Rich T p ↔ a.Rich T q := by
  rw [Rich,Rich,h.mem,a.agree_credit h,agree_partner h]

theorem agree_sent (h : Agree T p q) : a.sent T p = a.sent T q := by
  have he : (a.clients T p).card = (a.clients T q).card :=
    agree_card h _ (a.Weak T) (fun _ _ h => a.agree_weak h)
  simp only [sent,a.agree_rich h,he]

theorem agree_received (h : Agree T p q) : a.received T p = a.received T q := by
  have he : (a.donors T p).card = (a.donors T q).card :=
    agree_card h _ (a.Rich T) (fun _ _ h => a.agree_rich h)
  simp only [received,a.agree_weak h,he]

theorem sent_identity (T : Set Pt) (p : Pt) :
    a.sent T p = ∑ q ∈ diamond p (a.D+1), if a.Rich T p ∧ a.Weak T q then 1 else 0 := by
  by_cases h : a.Rich T p
  · simp only [sent,h,clients,card_filter,if_true,true_and]
  · simp [sent,h]

theorem received_identity (T : Set Pt) (p : Pt) :
    a.received T p = ∑ q ∈ diamond p (a.D+1), if a.Rich T q ∧ a.Weak T p then 1 else 0 := by
  by_cases h : a.Weak T p
  · simp only [received,h,donors,card_filter,if_true,and_true]
  · simp [received,h]

theorem cancel {n : ℕ} (hn : 0 < n) (ht : Repeats n T) :
    ∑ p ∈ box n, a.sent T p = ∑ p ∈ box n, a.received T p := by
  simp_rw [sent_identity,received_identity]
  refine transport hn ht _ (fun p q => if a.Rich T p ∧ a.Weak T q then 1 else 0) ?_
  intro p q h d
  simp only [a.agree_rich h,a.agree_weak (h.shift d)]

theorem account (hc : Covers a.t a.r T) (p : Pt) :
    (if p ∈ T then 8 else 0) + a.sent T p ≤ a.credit T p + a.received T p ∧
    (8 < a.credit T p → (if p ∈ T then 8 else 0) + a.sent T p < a.credit T p + a.received T p) := by
  unfold sent received
  by_cases hr : a.Rich T p
  · have := a.rich_strict hr
    rw [if_pos hr]
    split_ifs <;> omega
  rw [if_neg hr]
  by_cases hw : a.Weak T p
  · have := a.requests hw hc
    rw [if_pos hw]
    split_ifs <;> omega
  rw [if_neg hw]
  by_cases hp : p ∈ T
  · have hh : 8 ≤ a.credit T p := le_of_not_gt fun h => hw ⟨hp,h⟩
    rw [if_pos hp]; omega
  · rw [if_neg hp]; omega

theorem average {n : ℕ} (hn : 0 < n) (ht : Repeats n T) (hc : Covers a.t a.r T) :
    (sites T n).card*8 ≤ ∑ p ∈ box n, a.credit T p ∧
    ((sites T n).card*8 = ∑ p ∈ box n, a.credit T p → ∀ p, a.credit T p ≤ 8) := by
  let f (p : Pt) := (if p ∈ T then 8 else 0) + a.sent T p
  let g (p : Pt) := a.credit T p + a.received T p
  have hf : ∑ p ∈ box n, f p = (sites T n).card*8 + ∑ p ∈ box n, a.received T p := by
    unfold f; rw [sum_add_distrib,tower_const,a.cancel hn ht]
  have hg : ∑ p ∈ box n, g p = (∑ p ∈ box n, a.credit T p) + ∑ p ∈ box n, a.received T p :=
    sum_add_distrib
  have hle : ∀ p, f p ≤ g p := fun p => (a.account hc p).1
  have h := sum_le_sum (s := box n) (fun p _ => hle p)
  rw [hf,hg] at h
  refine ⟨by omega,?_⟩
  intro he p
  have hw := eq_of_pointwise hn ht f g hle
    (by intro x y h; simp only [f,h.mem,a.agree_sent h])
    (by intro x y h; simp only [g,a.agree_credit h,a.agree_received h])
    (by rw [hf,hg,he]) p
  exact le_of_not_gt fun hgt => ((a.account hc p).2 hgt).ne hw

end Broadcast.Shell.Spec
end
