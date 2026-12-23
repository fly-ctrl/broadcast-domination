import Broadcast.StripDifference
/-! Pair a point in the half-open square with the opposite halves
of both coordinate intervals. The two kernel values sum to 2(t+n);
their tower indicators agree. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid

variable {T : Set Pt} {n : ℕ}

theorem AxisPeriods.repeats (h : AxisPeriods n T) : Repeats n T := by
  apply axis_repeats
  · simpa [two_mul] using h.1.add h.1
  · simpa [two_mul] using h.2.add h.2

namespace Stride
open Raw

def flip (n : ℕ) (v : Pt) : Pt := (back n v.1,back n v.2)

theorem flip_ok {v : Pt} (hv : v∈box n) :
    flip n v∈box n ∧ flip n (flip n v)=v := by
  simp [mem_box,flip,back,Prod.ext_iff] at *;split_ifs <;> omega

theorem flip_period (h : AxisPeriods n T) (v : Pt) :
    IsPeriod T (flip n v-v) := by
  obtain ⟨i,j⟩ := v
  by_cases hi : i<0 <;> by_cases hj : j<0
  · simpa [flip,back,hi,hj] using h.1.add h.2
  · simpa [flip,back,hi,hj] using h.1.add h.2.neg
  · simpa [flip,back,hi,hj] using h.1.neg.add h.2
  · simpa [flip,back,hi,hj] using h.1.neg.add h.2.neg

theorem pair (h : AxisPeriods n T) (p : Pt) (t : ℕ) {v : Pt} (hv : v∈box n) :
    term (t+n+n) T p v+term (t+n+n) T p (flip n v) = 2*(t+n)*bit T (p+v) := by
  have hb : bit T (p+flip n v)=bit T (p+v) :=
    bit_eq.mpr (by simpa [add_assoc] using flip_period h v (p+v))
  rw [term,term,hb,←add_mul]
  apply congrArg (· * bit T (p+v))
  simp [kernel,power,dist,mem_box,flip,back] at *;split_ifs <;> omega

theorem box_sum (h : AxisPeriods n T) (hn : 0<n) (p : Pt) (t : ℕ) :
    ∑ v∈box n, term (t+n+n) T p v=(t+n)*(sites T n).card := by
  have he : ∑ v∈box n, term (t+n+n) T p v=
      ∑ v∈box n, term (t+n+n) T p (flip n v) := by
    apply sum_bij' (fun v _ => flip n v) (fun v _ => flip n v)
    · exact fun _ hv => (flip_ok hv).1
    · exact fun _ hv => (flip_ok hv).1
    · exact fun _ hv => (flip_ok hv).2
    · exact fun _ hv => (flip_ok hv).2
    · intro v hv; rw [(flip_ok hv).2]
  have hb : ∑ v∈box n, bit T (p+v)=(sites T n).card := by
    simp_rw [add_comm p]
    rw [sum_shift hn (bit T) (fun v => bit_eq.mpr (h.repeats v)) p]
    simpa only [mul_one,bit] using tower_const n 1 T
  have hx := sum_congr (s₁:=box n) rfl fun v hv => pair h p t hv
  rw [sum_add_distrib,←he,←mul_sum,hb,mul_assoc] at hx
  omega

theorem signal_difference (h : AxisPeriods n T) (hn : 0<n) (p : Pt) (t : ℕ) :
    rawSignal (t+n+n) T p+rawSignal t T p=
      2*rawSignal (t+n) T p+(t+n)*(sites T n).card := by
  have h₁ := first_diff h t p
  have h₂ := first_diff h (t+n) p
  have h₃ := second_diff h t p
  rw [box_sum h hn] at h₃
  omega

end Stride

def signalError (T : Set Pt) (p : Pt) (t : ℕ) :=
  (rawSignal t T p:ℝ)-density T*mass t t

theorem error_step (h : AxisPeriods n T) (hn : 0<n) (p : Pt) (t : ℕ) :
    signalError T p (t+n+n)+signalError T p t=2*signalError T p (t+n) := by
  have hx : (rawSignal (t+n+n) T p:ℝ)+rawSignal t T p=
      2*rawSignal (t+n) T p+(t+n:ℝ)*(sites T n).card := by
    exact_mod_cast Stride.signal_difference h hn p t
  have hd : density T * (4*(n:ℝ)^2)=(sites T n).card := by
    rw [density_period hn h.repeats,box_card]
    push_cast;field_simp
  simp only [signalError,raw_formula,Nat.cast_add]
  linear_combination hx - (t+n:ℝ)*hd

theorem two_blocks (h : AxisPeriods n T) (hn : 0<n) (p : Pt) (u j : ℕ) :
    signalError T p (u+j*n) = signalError T p u +
      (j:ℝ)*(signalError T p (u+n)-signalError T p u) := by
  have step (i : ℕ) : signalError T p (u+i*n+n)-signalError T p (u+i*n)=
      signalError T p (u+n)-signalError T p u := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul,←add_assoc]
      linarith only [ih,error_step h hn p (u+i*n)]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,←add_assoc,Nat.cast_add,Nat.cast_one]
    linarith only [ih,step j]

end Broadcast.Grid
end
