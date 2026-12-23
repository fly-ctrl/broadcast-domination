import Broadcast.LowMasks

/-! Monotone lower prices under extension. Total signal may be large,
so only the genuinely exceptional transitions invoke the small check. -/
namespace Broadcast.Packed.Scale

def Valid (a : Scale) := 3 ≤ a.r ∧ a.r ≤ 4 ∧ a.factor*a.unit = 240

variable {a : Scale} {L : List Row} {d : Row}

theorem base_bound (h : a.Valid) (d : Row) (s : ℕ) :
    a.base d s * s ≤ 240*d.amt*(s-a.r) := by
  rw [base,mul_assoc,← h.2.2]
  have hm := Nat.mul_div_le (a.unit*d.amt*(s-a.r)) s
  calc
    _ ≤ a.factor * (a.unit*d.amt*(s-a.r)) :=
      Nat.mul_le_mul_left _ (by rwa [Nat.mul_comm])
    _ = _ := by ring

theorem base_mono {m n : ℕ} (h : m ≤ n) (d : Row) : a.base d m ≤ a.base d n := by
  unfold base
  apply Nat.mul_le_mul_left
  by_cases hm : m ≤ a.r
  · simp [Nat.sub_eq_zero_of_le hm]
  apply (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < m by omega)
  have hi : (m-a.r)*n ≤ (n-a.r)*m := by
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm m n]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left a.r h) _
  calc
    _ = (m*(a.unit*d.amt*(m-a.r)/m))*n := by ring
    _ ≤ a.unit*d.amt*(m-a.r)*n := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
    _ ≤ m*(a.unit*d.amt*(n-a.r)) := by
      rw [mul_assoc (a.unit*d.amt), mul_comm m (a.unit*d.amt*(n-a.r)),
        mul_assoc (a.unit*d.amt) (n-a.r)]
      exact Nat.mul_le_mul_left _ hi

theorem review_at (h : a.Review L) {m : ℕ} (hm : m ≼ₘ small)
    (hs : a.r < sig m) (h₅ : sig m ≤ 5) :
    (∀ d ∈ L, m.testBit d.id = true →
      a.fee d m (sig m) ≤ a.base d 6 ∧ (sig m = 5 ∨
        ∀ i ∈ units, m.testBit i = true ∨ a.fee d m (sig m) ≤ a.fee d (m ||| 2^i) 5)) ∧
      a.debit m (sig m) L ≤ 240*(sig m-a.r) := by
  have hh := h m hm h₅
  simp only [review,not_le.mpr hs,decide_false,Bool.false_or,Bool.and_eq_true,
    List.all_eq_true,checkOne,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq] at hh
  exact ⟨fun d hd hi => (hh.1 d hd).resolve_left (by simp [hi]),hh.2⟩

theorem fee_mono (hv : a.Valid) (h : a.Review L) (hd : d ∈ L)
    {m n : ℕ} (hm : m ≼ₘ n) (hn : n ≼ₘ small) (hi : m.testBit d.id = true) :
    a.fee d m (sig m) ≤ a.fee d n (sig n) := by
  have hl := sig_le hm hn
  by_cases hs : sig m ≤ a.r
  · simp [fee,hs]
  by_cases hx : 5 < sig n
  · have he : a.fee d n (sig n) = a.base d (sig n) := by
      unfold fee
      rw [if_neg (by omega),if_neg (by omega)]
    rw [he]
    by_cases hz : sig m ≤ 5
    · exact ((review_at h (hm.trans hn) (by omega) hz).1 d hd hi).1.trans
        (base_mono (by omega : 6 ≤ sig n) d)
    · rw [fee,if_neg hs,if_neg hz]
      exact base_mono hl _
  by_cases he : m = n
  · exact he ▸ le_rfl
  have ha := sig_strict hm he hn
  have hr := hv.1
  obtain ⟨i,h₁,h₂,h₃⟩ := increment hm he hn (by omega)
  have hj := ((review_at h (hm.trans hn) (by omega) (by omega)).1 d hd hi).2
  have hh := ((hj.resolve_left (by omega)) i h₁).resolve_left (by simp [h₂])
  rwa [h₃,← show sig n = 5 by omega] at hh

theorem price_cap (hv : a.Valid) (h : a.Review L) (hd : d ∈ L) {m : ℕ} (hm : m ≼ₘ small)
    (hi : m.testBit d.id = true) : a.fee d m (sig m) ≤ 240*d.amt := by
  have hb (s : ℕ) (hs : 0 < s) : a.base d s ≤ 240*d.amt := by
    apply le_of_mul_le_mul_right _ hs
    exact (base_bound hv _ _).trans (Nat.mul_le_mul_left _ (by omega))
  by_cases hs : sig m ≤ a.r
  · simp [fee,hs]
  by_cases hl : sig m ≤ 5
  · exact ((review_at h hm (by omega) hl).1 d hd hi).1.trans (hb _ (by decide))
  · rw [fee,if_neg hs,if_neg hl]
    exact hb _ (by omega)

end Broadcast.Packed.Scale
