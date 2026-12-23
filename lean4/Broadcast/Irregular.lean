import Broadcast.SideCosts

/-! §6. The entire cost of irregular holes is paid by bad towers alone. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Long.Params
variable (a : Params)

def bad (S : Finset P) := S.filter (fun q => ¬ a.Good S q)
def clean (S : Finset P) := S.filter (a.Good S)

theorem irregular_cover {Z S : Finset P}
    (h : ∀ p ∈ Z, ¬ a.Regular S p) (q : P) :
    ∑ p ∈ Z, a.sig p q ≤ ∑ x ∈ a.bad S, ∑ p ∈ Z.filter (fun p => close a.W p x), a.sig p q := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro p hp
  have ht := h p hp
  unfold Regular at ht
  push Not at ht
  obtain ⟨x,hx,hc,hb⟩ := ht
  have h' := single_le_sum (s := a.bad S) (f := fun x => if close a.W p x then a.sig p q else 0)
    (fun _ _ => by split <;> first | apply sig_nn | exact le_rfl)
    (show x ∈ a.bad S from mem_filter.mpr ⟨hx,hb⟩)
  rwa [if_pos hc] at h'

theorem irregular_raw {Z S : Finset P} (hv : ∀ p ∈ Z, valid p)
    (ho : ∀ p ∈ Z, a.Hole S p) (hi : ∀ p ∈ Z, ¬ a.Regular S p) :
    4 * (∑ q ∈ S, ∑ p ∈ Z, a.sig p q) ≤
      (a.bad S).card * ((3*a.D+132*a.r)*a.r^2) := by
  have hD := a.pos
  have hr := a.hr
  have hb : 4*(∑ q ∈ a.bad S, ∑ p ∈ Z, a.sig p q) ≤
      (a.bad S).card * ((a.D+2*a.r)*a.r^2) := by
    rw [mul_sum,← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro q hq
    have hq' : q ∈ S := (mem_filter.mp hq).1
    have hj := a.strips (T := {q}) (Z := Z) (M := a.D+2*a.r) (by omega) hv
      (by intro z hz p hp; rw [mem_singleton] at hz; subst z; exact ho _ hp _ hq')
      (a.single_line hv q)
    rwa [sum_singleton] at hj
  have hg : 4*(∑ q ∈ a.clean S, ∑ p ∈ Z, a.sig p q) ≤
      (a.bad S).card * (2*(a.D+65*a.r)*a.r^2) := by
    have hh := sum_le_sum (s := a.clean S) (fun q _ => a.irregular_cover hi q)
    rw [sum_comm (s := a.clean S) (t := a.bad S)] at hh
    apply le_trans (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℤ) ≤ 4))
    rw [mul_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x _
    let G := Z.filter fun p => close a.W p x
    have hc : ∀ p ∈ G, valid p ∧ close a.W p x := by
      intro p hp
      exact ⟨hv p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    have hs : ∀ q ∈ a.clean S, q ∈ S ∧ a.Good S q := fun _ h => mem_filter.mp h
    exact a.strips (by omega) (fun p h => (hc p h).1)
      (fun q hq p hp => ho _ (mem_filter.mp hp).1 _ (hs q hq).1) (a.clipped hs hc)
  have he : (∑ q ∈ a.clean S, ∑ p ∈ Z, a.sig p q) +
      (∑ q ∈ a.bad S, ∑ p ∈ Z, a.sig p q) = ∑ q ∈ S, ∑ p ∈ Z, a.sig p q :=
    sum_filter_add_sum_filter_not S (a.Good S) _
  linarith only [he,hb,hg]

theorem irregular_cost {Z S : Finset P} (hv : ∀ p ∈ Z, valid p)
    (ho : ∀ p ∈ Z, a.Hole S p) (hi : ∀ p ∈ Z, ¬ a.Regular S p)
    (hc : ∀ p ∈ Z, a.Supply S p) :
    2*area Z ≤ ∑ q ∈ a.bad S, a.loss S q := by
  have hs : (Z.card:ℤ)*a.r ≤ ∑ q ∈ S, ∑ p ∈ Z, a.sig p q := by
    rw [sum_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum hc
  have hb : ((a.bad S).card:ℤ)*(5*a.D*a.r) ≤ ∑ q ∈ a.bad S, a.loss S q := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q hq => le_of_not_gt (mem_filter.mp hq).2
  have hr := a.hr
  have hd := a.hd
  have hh : 3*a.D+132*a.r ≤ 5*a.D := by omega
  have htop := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (sq_nonneg a.r))
    (Int.natCast_nonneg (a.bad S).card)
  apply le_trans _ hb
  apply le_of_mul_le_mul_right _ (by omega : 0 < a.r)
  unfold area
  linarith only [hs, a.irregular_raw hv ho hi, htop]

end Broadcast.Long.Params
end
