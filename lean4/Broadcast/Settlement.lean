import Broadcast.Offers
/-! Check minimal second-line payments and lift the inequalities
to the actual (possibly strictly larger) two incoming bit sets. -/
namespace Broadcast.Quarter
open Packed Finset

variable {a x y j k : ℕ} {avoid : Bool}
theorem lift_settlement (h : Admissible a x y) (hj : j ≼ₘ x) (hk : k ≼ₘ y)
    (hav : avoid=true → has x center=false)
    (hs : settleAt a (score a) j k avoid=true) :
    7905 + charged a x ≤ 32*(score a+count x+count y) + earned a y := by
  let m := matched a j avoid
  let base := 32*(score a+count k)+32*count j
  let extra := earned a k+32*count (a &&& col6)
  have hu := matched_bound (a:=a) h.2.1 hj hav
  have hv := value_mono hu
  have he := earned_mono (a:=a) hk h.2.2.1
  have hc := count_mono hj (h.2.1.trans (col_sub.trans ones_sub))
  have hg : (7905 ≤ base ∧ 7905 + value m ≤ base + 32*count (a &&& col6)) ∨
      (7905 ≤ base + earned a k ∧
        (7905+value m ≤ base+extra ∨ byCount m (32*(score a+count k)+extra) (count j) 8=true)) := by
    change (bif Nat.ble 7905 base && Nat.ble (7905+value m) (base+32*count (a &&& col6))
      then true else Nat.ble 7905 (base+earned a k) &&
        (Nat.ble (7905+value m) (base+extra) ||
          byCount m (32*(score a+count k)+extra) (count j) 8)) = true at hs
    cases hh : Nat.ble 7905 base && Nat.ble (7905+value m) (base+32*count (a &&& col6))
    · rw [hh,Bool.cond_false] at hs
      exact .inr (by simpa only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] using hs)
    · exact .inl (by simpa only [Bool.and_eq_true,Nat.ble_eq] using hh)
  change 7905+(value (gateX a &&& giveX x)-32*count (a &&& col6)) ≤ _
  change value (gateX a &&& giveX x) ≤ value m at hv
  rcases hg with ⟨h₁,h₂⟩|⟨h₁,h₂|h₃⟩
  · unfold base at *;omega
  · unfold base extra at *;omega
  · obtain ⟨hu',hs',_⟩ := class_of h.2.1
    have hm := value_mono (meet_sub hu ((below_right _ _).trans hs'))
    have hh := size_bound h₃ hu'
    rw [max_eq_right hc] at hh
    change value (gateX a &&& giveX x) ≤ value (m &&& sizeAt (count x)) at hm
    unfold base extra at *
    omega

theorem paid_excludes (v : Violation a x y) (hj : j ≼ₘ x) (hk : k ≼ₘ y)
    (hav : avoid=true → has x center=false)
    (hs : settleAt a (score a) j k avoid=true) : False :=
  (not_lt_of_ge (lift_settlement v.ok hj hk hav hs)) v.low

end Broadcast.Quarter
