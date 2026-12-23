import Broadcast.Stripes
/-! At signal 4 the holes are independent. Two holes separated by
two axial steps would force a tower with three occupied neighbours.
Consequently every three consecutive cells on either axis contain
exactly two towers. -/
namespace Broadcast.Grid.Rule
variable {Y : Field}

theorem isolated (h : Rule Y 4) {x y : ℤ} (he : Y x y = 0) :
    Y (x+1) y = 1 ∧ Y (x-1) y = 1 ∧ Y x (y+1) = 1 ∧ Y x (y-1) = 1 := by
  have hh := h.signal x y
  unfold cross at hh
  have := h.binary (x+1) y
  have := h.binary (x-1) y
  have := h.binary x (y+1)
  have := h.binary x (y-1)
  omega

theorem separated (h : Rule Y 4) (x y : ℤ) : 1 ≤ Y (x+1) y + Y (x-1) y := by
  by_contra! he
  have h₁ := h.isolated (show Y (x+1) y = 0 by omega)
  have h₂ := h.isolated (show Y (x-1) y = 0 by omega)
  rw [add_sub_cancel_right] at h₁
  have hh := h.signal x y
  have hh' := h.signal x (y+1)
  unfold cross at hh hh'
  rw [add_sub_cancel_right] at hh'
  have := h.binary x (y-1)
  omega

theorem row_three (h : Rule Y 4) (x y : ℤ) : Y (x-1) y + Y x y + Y (x+1) y = 2 := by
  have hh := h.signal x y
  unfold cross at hh
  have h₁ := h.separated x y
  have h₂ := h.swapped.separated y x
  unfold flip at h₂
  have := h.binary (x-1) y
  have := h.binary (x+1) y
  have := h.binary x y
  by_cases he : Y x y = 0
  · have := h.isolated he; omega
  · omega

theorem col_three (h : Rule Y 4) (x y : ℤ) : Y x (y-1) + Y x y + Y x (y+1) = 2 :=
  h.swapped.row_three y x

def diag (s : ℤ) (b : Bool) : Field :=
  fun x y => if (x-(if b then y else -y)-s)%3 = 0 then 0 else 1

theorem diag_rule (s : ℤ) (b : Bool) : Rule (diag s b) 4 := by
  refine ⟨fun x y => by unfold diag; split_ifs <;> decide,fun x y => ?_⟩
  cases b <;> unfold cross diag <;> simp only [if_true,Bool.false_eq_true,if_false] <;>
    split_ifs <;> omega

def Seed (Y : Field) := (Y 0 0,Y 0 1,Y 0 2,Y 1 0,Y 1 1,Y 1 2)

theorem candidates (h : Rule Y 4) : ∃ (s : Fin 3) (b : Bool), Seed Y = Seed (diag s.val b) := by
  have h₀ : Y 0 0 + Y 0 1 + Y 0 2 = 2 := h.col_three 0 1
  have h₁ : Y 1 0 + Y 1 1 + Y 1 2 = 2 := h.col_three 1 1
  have hh (j : ℤ) : 1 ≤ Y 0 j + Y 1 j := by
    have hh := h.row_three 0 j
    rw [zero_add] at hh
    have := h.binary (0-1) j
    omega
  let y (i j : ℤ) : Fin 2 := ⟨Y i j, Nat.lt_succ_of_le (h.binary _ _)⟩
  have test : ∀ a b c d e f : Fin 2,
      a.val+b.val+c.val = 2 → d.val+e.val+f.val = 2 →
      1 ≤ a.val+d.val → 1 ≤ b.val+e.val → 1 ≤ c.val+f.val →
      ∃ (s : Fin 3) (b' : Bool),
        (a.val,b.val,c.val,d.val,e.val,f.val) = Seed (diag s.val b') := by decide +kernel
  exact test (y 0 0) (y 0 1) (y 0 2) (y 1 0) (y 1 1) (y 1 2) h₀ h₁ (hh 0) (hh 1) (hh 2)

theorem col_agree {Z : Field} (h : Rule Y 4) (g : Rule Z 4) (x : ℤ)
    (h₀ : Y x 0 = Z x 0) (h₁ : Y x 1 = Z x 1) (y : ℤ) : Y x y = Z x y := by
  let Q (j : ℤ) := Y x j = Z x j
  have step (j : ℤ) (hj : Q j ∧ Q (j+1)) :
      (Q (j+1) ∧ Q (j+1+1)) ∧ (Q (j-1) ∧ Q (j-1+1)) := by
    have h₂ := h.col_three x j
    have h₃ := g.col_three x j
    have h₄ := h.col_three x (j+1)
    have h₅ := g.col_three x (j+1)
    rw [add_sub_cancel_right] at h₄ h₅
    rw [sub_add_cancel]
    unfold Q at *
    omega
  exact (int_spread (fun j => Q j ∧ Q (j+1)) (a := 0) ⟨h₀,by simpa [Q]⟩ step y).1

theorem diag_iff : Rule Y 4 ↔ ∃ (s : Fin 3) (b : Bool), Y = diag s.val b := by
  constructor
  · intro h
    obtain ⟨s,b,he⟩ := h.candidates
    simp only [Seed,Prod.mk.injEq] at he
    have g := diag_rule s.val b
    exact ⟨s,b,h.determined g (h.col_agree g _ he.1 he.2.1)
      (h.col_agree g _ he.2.2.2.1 he.2.2.2.2.1)⟩
  · rintro ⟨s,b,rfl⟩; exact diag_rule s.val b

end Broadcast.Grid.Rule
