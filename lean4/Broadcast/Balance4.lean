import Broadcast.Mono4

/-! The receiver side of the strength-four price bound, including
all masks of signal greater than 5. -/
namespace Broadcast.Packed

def Layout (L : List Row) : Prop :=
  L.map Row.id = localIDs ∧ L.all (fun d => d.amt == weight d.id && d.pos + d.id == 504) = true ∧ (L.map Row.amt).sum = 44

instance (L : List Row) : Decidable (Layout L) := by unfold Layout; infer_instance

def activeSum (L : List Row) (m : ℕ) :=
  (L.map fun d => if m.testBit d.id then d.amt else 0).sum

theorem active_sig {L : List Row} (h : Layout L) {m : ℕ} (hm : m ≼ₘ small) :
    activeSum L m = sig m := by
  rw [dot hm,activeSum,tally,← h.1,List.map_map]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro d hd
  have he := List.all_eq_true.mp h.2.1 d hd
  simp only [Bool.and_eq_true,beq_iff_eq] at he
  simp only [Function.comp_apply,he.1]

theorem amounts {L : List Row} (h : Layout L) : (L.map Row.amt).sum = 44 := h.2.2

attribute [local irreducible] sig weight
namespace Scale
variable {a : Scale} {L : List Row}

theorem high (hv : a.Valid) (L : List Row) (m s : ℕ) (hh : 5 < s) :
    a.debit m s L * s ≤ 240*activeSum L m*(s-a.r) := by
  have hr := hv.2.1
  induction L with
  | nil => simp [activeSum,debit]
  | cons d L ih =>
    simp only [activeSum,List.map_cons,List.sum_cons,debit] at *
    rw [fee,if_neg (by omega),if_neg (by omega)]
    cases he : m.testBit d.id
    · simpa using ih
    · simp only [cond_true,if_true,add_mul,mul_add]
      linarith only [ih,base_bound hv d s]

theorem costs (hv : a.Valid) (h : a.Review L) (hl : Layout L) {m : ℕ}
    (hm : m ≼ₘ small) (hs : a.r ≤ sig m) :
    240*a.r + a.debit m (sig m) L ≤ 240*sig m := by
  by_cases hh : 5 < sig m
  · have hb := high hv L m _ hh
    rw [active_sig hl hm,mul_assoc,mul_comm (sig m),← mul_assoc] at hb
    have he := le_of_mul_le_mul_right hb (by omega : 0 < sig m)
    omega
  by_cases he : a.r < sig m
  · have := (review_at h hm he (by omega)).2
    omega
  have hd (R : List Row) : a.debit m (sig m) R = 0 := by
    induction R with
    | nil => rfl
    | cons d R ih => simp [debit,fee,le_of_not_gt he,ih]
  rw [hd]
  omega

def residual (a : Scale) (m : ℕ) (d : Row) :=
  if m.testBit d.id then 240*d.amt - a.fee d m (sig m) else 0

theorem combine {v w x y z : ℕ} (h : x+y = 240*z) (h' : w ≤ 240*v) :
    (240*v-w+x)+(w+y) = 240*(v+z) := by omega

theorem residual_aux (a : Scale) (m s : ℕ) (R : List Row)
    (h : ∀ d ∈ R, m.testBit d.id = true → a.fee d m s ≤ 240*d.amt) :
    (R.map (fun d => if m.testBit d.id then 240*d.amt - a.fee d m s else 0)).sum
      + a.debit m s R = 240*activeSum R m := by
  induction R with
  | nil => simp [debit,activeSum]
  | cons d R ih =>
    specialize ih (fun x hx => h x (List.mem_cons_of_mem d hx))
    simp only [List.map_cons,List.sum_cons,debit,activeSum] at *
    cases he : m.testBit d.id
    · simp only [Bool.false_eq_true,cond_false,if_false,zero_add]
      exact ih
    · have hh := h d (List.mem_cons_self ..) he
      simp only [cond_true,if_true]
      exact combine ih hh

theorem residual_sum (hv : a.Valid) (h : a.Review L) {m : ℕ} (hm : m ≼ₘ small) :
    (L.map (a.residual m)).sum + a.debit m (sig m) L = 240*activeSum L m :=
  residual_aux a m (sig m) L fun _ hd => price_cap hv h hd hm

theorem subtract {x y z r : ℕ} (h : x+y=240*z) (h' : 240*r+y ≤ 240*z) :
    240*r ≤ x := by omega

theorem enough (hv : a.Valid) (h : a.Review L) (hl : Layout L) {m : ℕ}
    (hm : m ≼ₘ small) (hs : a.r ≤ sig m) :
    240*a.r ≤ (L.map (a.residual m)).sum := by
  have he := residual_sum hv h hm
  rw [active_sig hl hm] at he
  exact subtract he (costs hv h hl hm hs)

end Scale
end Broadcast.Packed
