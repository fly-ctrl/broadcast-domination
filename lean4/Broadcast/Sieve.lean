import Broadcast.Inverse
/-! For 3 ≤ r ≤ t < 22 and p ≤ t a single numerical cutoff suffices
for both optimization problems. The arithmetic comparison for the
standard class is checked independently. -/
namespace Broadcast.Grid.Index
variable {t r : ℕ} {p q z w : ℤ}

def Extra (t r : ℕ) (p q z w : ℤ) :=
  t=r ∧ ((t=3 ∧ p=2 ∧ q=0 ∧ z=1 ∧ w=5) ∨
    (t=4 ∧ p=4 ∧ q=0 ∧ (z=1 ∨ z=3) ∧ w=5) ∨
    (t=5 ∧ p=4 ∧ q=0 ∧ z=1 ∧ w=7) ∨
    (t=15 ∧ p=14 ∧ q=4 ∧ z=9 ∧ w=17) ∨
    (t=16 ∧ p=15 ∧ q=5 ∧ z=10 ∧ w=18))

def cutoff (t r : ℕ) := best t r -
  if t=r ∨ r=3 then 0 else if r=12 ∧ t=18 then 10
  else if r=13 ∧ (t=18 ∨ t=19) then 6 else 2

theorem cutoff_le (t r : ℕ) : cutoff t r ≤ best t r := by unfold cutoff; split_ifs <;> omega

def saved (t r : ℕ) (p q z w : ℤ) :=
  H p q z w = best t r ∧
    (First t r p q z w ∨ Second t r p q z w ((p-q)/2) ∨ Extra t r p q z w)

set_option synthInstance.maxSize 5000 in
instance (t r : ℕ) (p q z w : ℤ) : Decidable (saved t r p q z w) := by
  unfold saved First Second Extra; infer_instance

def heightLimit (t r : ℕ) (p : ℤ) :=
  (r*excess t r 0-3*total t r p r)/(3*r)

def sweep (t r : ℕ) : Bool :=
  let a := cutoff t r
  (interval 1 t).all fun p =>
    let b := heightLimit t r p
    decide (b<a) || (interval 0 p).all fun q =>
      decide (p%2≠q%2) || (interval 0 (p-1)).all fun z =>
        (inner (a-q*z) (b-q*z) p).all fun w =>
          decide (w<p) || decide (z%2≠w%2) || catches t r p q z w ||
            decide (saved t r p q z w)

theorem Case.limit (h : Case t r p q z w) : H p q z w ≤ heightLimit t r p := by
  have he := h.pair_bound
  rw [heightLimit,total_eq]
  apply (Int.le_ediv_iff_mul_le (by have := h.hr; omega : 0 < 3*(r:ℤ))).mpr
  unfold excess at he ⊢
  linarith only [he]

theorem Case.of_sweep (h : Case t r p q z w) (hp : p ≤ t)
    (ha : cutoff t r ≤ H p q z w) (hc : sweep t r = true) : saved t r p q z w := by
  have hb := h.limit
  simp only [sweep,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
  have hh := hc p (segment_mem h.hp hp)
  have hq := (hh.resolve_left (not_lt.mpr (ha.trans hb))) q (segment_mem h.hq h.le)
  have hz := (hq.resolve_left (not_not.mpr h.hpq)) z (segment_mem h.hz (by have := h.lt; omega))
  have hw := hz w (inner_mem h.hp (by unfold H at ha; linarith) (by unfold H at hb; linarith))
  rw [h.escape] at hw
  exact hw.resolve_left (by simp only [Bool.false_eq_true,or_false,not_or,not_lt,not_not]; exact ⟨h.hw,h.hzw⟩)

end Broadcast.Grid.Index
