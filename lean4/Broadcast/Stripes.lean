import Broadcast.CrossRule
/-! A direct proof without a preliminary periodicity hypothesis.
At signal 3 a pair of equal horizontal neighbours forces an entire
strip. Horizontal and vertical strips cannot cross. -/
namespace Broadcast.Grid

def flip (Y : Field) : Field := fun x y => Y y x

theorem int_spread (P : ℤ → Prop) {a : ℤ} (h : P a)
    (hs : ∀ x, P x → P (x+1) ∧ P (x-1)) (x : ℤ) : P x := by
  suffices hh : ∀ i : ℤ, P (a+i) from by simpa using hh (x-a)
  intro i
  induction i using Int.induction_on with
  | zero => simpa
  | succ i ih => rw [← add_assoc]; exact (hs _ ih).1
  | pred i ih => rw [← add_sub_assoc]; exact (hs _ ih).2

namespace Rule
variable {Y Z : Field} {r : ℕ}

theorem swapped (h : Rule Y r) : Rule (flip Y) r := by
  refine ⟨fun x y => h.binary y x,fun x y => ?_⟩
  have := h.signal y x
  unfold cross at *
  unfold flip
  omega

theorem determined (h : Rule Y r) (h' : Rule Z r)
    (h₀ : ∀ y, Y 0 y = Z 0 y) (h₁ : ∀ y, Y 1 y = Z 1 y) : Y = Z := by
  let Q (x : ℤ) := ∀ y, Y x y = Z x y
  have next (x : ℤ) (he : Q x) (y : ℤ) :
      Y (x+1) y + Y (x-1) y = Z (x+1) y + Z (x-1) y := by
    have hi := (h.signal x y).trans (h'.signal x y).symm
    unfold cross at hi
    rw [he y,he (y+1),he (y-1)] at hi
    omega
  have hstep (x : ℤ) (hx : Q x ∧ Q (x+1)) :
      (Q (x+1) ∧ Q (x+1+1)) ∧ (Q (x-1) ∧ Q (x-1+1)) := by
    rw [sub_add_cancel]
    refine ⟨⟨hx.2,fun y => ?_⟩,fun y => ?_,hx.1⟩
    · have := next _ hx.2 y
      rw [add_sub_cancel_right,hx.1 y] at this
      omega
    · have := next _ hx.1 y
      rw [hx.2 y] at this
      omega
  exact funext fun x => funext (int_spread (fun i => Q i ∧ Q (i+1)) (a := 0)
    ⟨h₀,by simpa [Q]⟩ hstep x).1

theorem paired (h : Rule Y 3) {x y : ℤ} (he : Y x y = Y (x+1) y) :
    Y x y + Y x (y+1) = 1 ∧ Y x y + Y x (y-1) = 1 ∧
    Y x (y+1) = Y (x+1) (y+1) ∧ Y x (y-1) = Y (x+1) (y-1) := by
  have h₀ := h.signal x y
  have h₁ := h.signal (x+1) y
  unfold cross at h₀ h₁
  rw [add_sub_cancel_right] at h₁
  have := h.binary (x-1) y
  have := h.binary (x+1+1) y
  have := h.binary x (y+1)
  have := h.binary x (y-1)
  have := h.binary (x+1) (y+1)
  have := h.binary (x+1) (y-1)
  by_cases h0 : Y x y = 0 <;> omega

theorem strip (h : Rule Y 3) {x y : ℤ} (he : Y x y = Y (x+1) y) (z : ℤ) :
    Y x z = Y (x+1) z := by
  exact int_spread (fun i => Y x i = Y (x+1) i) (a := y) he (fun _ hi => (paired h hi).2.2) z

def Alternates (Y : Field) := ∀ x y, Y x y + Y x (y+1) = 1

theorem dichotomy (h : Rule Y 3) : Alternates Y ∨ Alternates (flip Y) := by
  by_cases hh : ∃ x y, Y x y = Y (x+1) y
  · obtain ⟨x,y,he⟩ := hh
    left
    intro i j
    have h₁ := h.binary i j
    have h₂ := h.binary i (j+1)
    by_contra hn
    have hv : flip Y j i = flip Y (j+1) i := by unfold flip; omega
    have hv' := h.swapped.strip hv x
    have hh' := (h.paired (h.strip he j)).1
    unfold flip at hv'
    omega
  · right
    push Not at hh
    intro i j
    have := hh j i
    have := h.binary j i
    have := h.binary (j+1) i
    unfold flip
    omega

def band (s : ℤ) : Field := fun x y => if (x-2*y-s)%4 < 2 then 1 else 0

theorem band_rule (s : ℤ) : Rule (band s) 3 ∧ Alternates (band s) := by
  refine ⟨⟨fun x y => by unfold band; split <;> decide,fun x y => ?_⟩,fun x y => ?_⟩
  · unfold cross band
    split_ifs <;> omega
  · unfold band
    split_ifs <;> omega

theorem recognize_band (h : Rule Y 3) (ht : Alternates Y) :
    ∃ s : Fin 4, Y = band s.val := by
  have hs : ∃ s : Fin 4, Y 0 0 = band s.val 0 0 ∧ Y 1 0 = band s.val 1 0 := by
    have := h.binary 0 0
    have := h.binary 1 0
    rcases (show Y 0 0 = 0 ∨ Y 0 0 = 1 by omega) with h₀|h₀ <;>
      rcases (show Y 1 0 = 0 ∨ Y 1 0 = 1 by omega) with h₁|h₁
    · exact ⟨2,by rw [h₀,h₁]; decide⟩
    · exact ⟨1,by rw [h₀,h₁]; decide⟩
    · exact ⟨3,by rw [h₀,h₁]; decide⟩
    · exact ⟨0,by rw [h₀,h₁]; decide⟩
  obtain ⟨s,h₀,h₁⟩ := hs
  obtain ⟨hr,hb⟩ := band_rule s.val
  have hc (x : ℤ) (he : Y x 0 = band s.val x 0) (y : ℤ) : Y x y = band s.val x y := by
    apply int_spread (fun j => Y x j = band s.val x j) (a := 0) he
    intro j hj
    have := ht x j
    have := hb x j
    have hp := ht x (j-1)
    have hq := hb x (j-1)
    rw [sub_add_cancel] at hp hq
    omega
  exact ⟨s,h.determined hr (hc _ h₀) (hc _ h₁)⟩

theorem band_iff :
    Rule Y 3 ↔ ∃ s : Fin 4, Y = band s.val ∨ Y = flip (band s.val) := by
  constructor
  · intro h
    rcases h.dichotomy with ha|ha
    · obtain ⟨s,hs⟩ := h.recognize_band ha
      exact ⟨s,Or.inl hs⟩
    · obtain ⟨s,hs⟩ := h.swapped.recognize_band ha
      exact ⟨s,Or.inr (congrArg flip hs)⟩
  · rintro ⟨s,rfl|rfl⟩
    · exact (band_rule s.val).1
    · exact (band_rule s.val).1.swapped

end Rule
end Broadcast.Grid
