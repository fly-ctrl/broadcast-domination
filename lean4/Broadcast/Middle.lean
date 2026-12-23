import Broadcast.Projections
/-! The projection criterion extends to t≥22 at the determinant
levels needed for the exact optima. Check the single extreme
p=floor(2t/3), rather than enumerating four basis entries. -/
open Finset
namespace Broadcast.Grid.Index
variable {t r : ℕ} {p q z w m : ℤ}

def Gate (t r : ℕ) (m : ℤ) :=
  H₂ t r ≤ m ∨ e t r=0 ∧ 9*(C t r)^2-4*C t r-284 < 64*m

theorem Gate.threshold (h : Range t r) (hg : Gate t r m) : Threshold t r m := by
  have ht := h.lower
  have hc := h.cpos
  have ha : (3*N t r-16*d t r)^2 ≤ 64 := by
    obtain ⟨h₁,h₂⟩ := rounding t r
    rw [← show (8:ℤ)^2=64 by decide,sq_le_sq,abs_of_pos (by decide : 0 < (8:ℤ)),abs_le]
    omega
  unfold Threshold
  rcases hg with hb|⟨_,hb⟩
  · have hh := loss₂ t r
    rcases even_or_odd t r with he|he <;> rw [he] at hh <;> linarith
  · linarith

theorem high_after (h : Range t r) (ht : 22 ≤ t) (he : Threshold t r m) : High t r m := by
  let f := (t:ℤ)-r
  have ht' := h.ht
  have ha := mul_nonneg (show 0 ≤ (t:ℤ)-22 by omega) (show 0 ≤ (t:ℤ)+20 by omega)
  have hb := mul_nonneg (show 0 ≤ f by unfold f; omega) (show 0 ≤ 22*(t:ℤ)-7*f-42 by unfold f; omega)
  dsimp [f] at hb
  unfold Threshold C at he
  unfold High D
  linarith only [he,ha,hb]

def floorP (t : ℕ) := (2*(t:ℤ))/3
def total (t r : ℕ) (p : ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => total t r p i+(side t r p i)^2

theorem total_eq (t r : ℕ) (p : ℤ) : total t r p r = cost t r p := by
  have he (k : ℕ) : total t r p k = ∑ i ∈ range k, (side t r p i)^2 := by
    induction k with
    | zero => simp [total]
    | succ k ih => rw [total,ih,sum_range_succ]
  exact he r

def screen (t r : ℕ) :=
  let a := 3*total t r (floorP t) r
  let b := (r:ℤ)*excess t r 0
  decide (b < a+3*r*H₂ t r) &&
    (decide (e t r ≠ 0) || decide (64*b ≤ 64*a+3*r*(9*(C t r)^2-4*C t r-284)))

set_option maxHeartbeats 12000000 in
theorem screen_ok : ∀ t r : Fin 64,
    22 ≤ t.val → 2 ≤ r.val → r.val ≤ t.val → screen t.val r.val = true := by decide +kernel

theorem cost_mono (h : Range t r) (hp : 3*p ≤ 2*t) : cost t r (floorP t) ≤ cost t r p := by
  have := h.dmin; have := h.ht
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  apply pow_le_pow_left₀
  · simp only [side,floorP,abs_eq_max_neg]; omega
  · simp only [side,floorP]; omega

theorem Case.by_screen (h : Case t r p q z w) (ht : 22 ≤ t) (hg : Gate t r (H p q z w)) :
    2*(t:ℤ) < 3*p := by
  by_cases hu : 64 ≤ t
  · exact h.third hu (hg.threshold h.toRange)
  by_contra! hp
  have hr := h.hr; have := h.ht
  have hh : screen t r = true := screen_ok ⟨t,by omega⟩ ⟨r,by omega⟩ ht hr h.ht
  simp only [screen,total_eq,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hh
  have hb := h.pair_bound
  unfold excess at hh hb
  have he := cost_mono h.toRange hp
  rcases hg with hg|⟨he',hg⟩
  · linarith only [hh.1,hb,he,mul_le_mul_of_nonneg_left hg (Int.natCast_nonneg r)]
  · have ha := hh.2.resolve_left (not_not.mpr he')
    linarith only [ha,hb,he,mul_lt_mul_of_pos_left hg (by omega : (0:ℤ)<r)]

theorem Case.project_gate (h : Case t r p q z w) (ht : 22 ≤ t)
    (hd : (D t r)^2 < H p q z w) (hg : Gate t r (H p q z w)) :
    Project t r p q z w :=
  Large.project ⟨h,by omega,hd,high_after h.toRange ht (hg.threshold h.toRange),h.by_screen ht hg⟩

end Broadcast.Grid.Index
