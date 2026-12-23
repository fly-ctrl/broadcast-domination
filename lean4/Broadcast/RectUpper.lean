import Broadcast.PriceRim
import Broadcast.Growth
/-! The rectangle upper bound and the whole-range disproof in C. -/
namespace Broadcast.Board
open Grid

namespace Rim

theorem all_lengths (m n : ℕ) (hm : 16 ≤ m) (hn : 16 ≤ n) : ∃ h s, OK m n h s := by
  suffices aux : ∀ r a b : ℕ, a+b=r → 16 ≤ a → 16 ≤ b → ∃ h s, OK a b h s by
    exact aux _ _ _ rfl hm hn
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro a b hr ha hb
    by_cases hu : 33 ≤ a
    · obtain ⟨h,s,hs⟩ := ih (a-17+b) (by omega) (a-17) b rfl (by omega) hb
      refine ⟨h,s,?_⟩
      generalize he : a-17 = x at *
      have : a=x+17 := by omega
      subst a
      unfold OK at hs ⊢
      rw [widen (by omega) hb];nlinarith
    by_cases hv : 33 ≤ b
    · obtain ⟨h,s,hs⟩ := ih (a+(b-17)) (by omega) a (b-17) rfl ha (by omega)
      refine ⟨h,s,?_⟩
      generalize he : b-17 = x at *
      have : b=x+17 := by omega
      subst b
      unfold OK at hs ⊢
      rw [heighten ha (by omega)];nlinarith
    exact small ha (by omega) hb (by omega)

end Rim

theorem upper_C {m n : ℕ} (hm : 16 ≤ m) (hn : 16 ≤ n) :
    gamma 3 3 m n ≤ (3*m*n+6*m+6*n)/17-2 := by
  obtain ⟨h,s,hs⟩ := Rim.all_lengths m n hm hn
  have hh := gamma_le (Rim.cover hm hn h s)
  rw [Rim.total] at hh
  unfold Rim.OK at hs
  omega

theorem strict_C {m n : ℕ} (hm : 16 ≤ m) (hn : 16 ≤ n) :
    (3*m*n+6*m+6*n)/17-2 < old m n := by
  have hh : 5*(3*m*n+6*m+6*n)+255 ≤ 17*((m+2)*(n+2)) := by
    nlinarith [Nat.mul_le_mul hm hn]
  have : 35 ≤ 3*m*n+6*m+6*n := by omega
  unfold old
  omega

theorem all_counterexamples {m n : ℕ} (hm : 16 ≤ m) (hn : 16 ≤ n) :
    gamma 3 3 m n < old m n := lt_of_le_of_lt (upper_C hm hn) (strict_C hm hn)

end Broadcast.Board
