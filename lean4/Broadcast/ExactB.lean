import Broadcast.FreeClass
import Broadcast.Stability
import Broadcast.ClassLong
import Broadcast.ClassTwo
/-! Theorem B. The case predicates below are explicit displays of
patterns only: they include neither a density nor a coverage hypothesis. -/
namespace Broadcast.Grid

def Class3 (t : ℕ) (T : Set Pt) : Prop :=
  if h : 5 ≤ t then ∃ p b, T = (three t h).model p b
  else if t=4 then CopyOf T model13
  else if t=3 then CopyOf T model17
  else ∃ s : Fin 4, X T = Rule.band s.val ∨ X T = flip (Rule.band s.val)

def Class4 (t : ℕ) (T : Set Pt) : Prop :=
  if h : 5 ≤ t then ∃ p b, T = (four t h).model p b
  else if t=4 then CopyOf T model10 ∨ ∃ h, Recurs h ∧ CopyOf T (chain h)
  else if t=3 then CopyOf T model6 ∨
      ∃ h a, Recurs h ∧ Phases h a ∧ CopyOf T (pairs h a)
  else ∃ (s : Fin 3) (b : Bool), X T = Rule.diag s.val b

theorem minimizers_B (t : ℕ) (ht : 2 ≤ t) (T : Set Pt) :
    (Minimizer t 3 T ↔ Class3 t T) ∧ (Minimizer t 4 T ↔ Class4 t T) := by
  by_cases h : 5 ≤ t
  · rw [Class3,Class4,dif_pos h,dif_pos h]
    exact ⟨classify_three_long h T,classify_four_long h T⟩
  rcases show t=2 ∨ t=3 ∨ t=4 by omega with rfl|rfl|rfl
  · exact ⟨classify23 T,classify24 T⟩
  · exact ⟨classify33 T,classify34 T⟩
  · exact ⟨classify43 T,classify44 T⟩

theorem exact_B :
    (∀ T, ¬ Covers 1 3 T ∧ ¬ Covers 1 4 T) ∧
    delta 2 3 = 1/2 ∧ delta 3 3 = 3/17 ∧
    (∀ t : ℕ, 4 ≤ t → delta t 3 = 1/(2*(t:ℝ)^2-6*t+5)) ∧
    delta 2 4 = 2/3 ∧ delta 3 4 = 2/9 ∧
    (∀ t : ℕ, 4 ≤ t → delta t 4 = 1/(2*((t:ℝ)-2)^2+2)) ∧
    (∀ t, 2 ≤ t → ∀ T, (Minimizer t 3 T ↔ Class3 t T) ∧ (Minimizer t 4 T ↔ Class4 t T)) ∧
    (∀ h : ℤ → Bool, Covers 4 4 (chain h) ∧ density (chain h)=1/10 ∧
      (DoublyPeriodic (chain h) ↔ Recurs h) ∧
      (∀ c, ∃ a, Phases h a ∧ a 0=c) ∧
      ∀ a, Phases h a → Covers 3 4 (pairs h a) ∧ density (pairs h a)=2/9 ∧
        (DoublyPeriodic (pairs h a) ↔ Recurs h)) ∧
    (∀ T, Covers 3 3 T → ∀ s, density (exceptions T model17 s) ≤
      (diamond 0 (s+28)).card * 29952 * (17*density T/3-1)) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := numerical_B
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,minimizers_B,fun h =>
    ⟨chain_cover h,chain_density h,chain_periodic h,all_bits h,
      fun a ha => ⟨pairs_cover ha,pairs_density h a,pairs_periodic ha⟩⟩,
    fun _ => stability33⟩

end Broadcast.Grid
