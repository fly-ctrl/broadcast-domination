import Broadcast.HermiteBand
/-! A failing receiver for each lattice in the selected range suffices.
Both the list being screened and the contribution of every offset are
computed on the Lean side. -/
namespace Broadcast.Grid.Hermite
variable {a b : ℤ} {h : Code} {t r : ℕ}

def miss (h : Code) (t r : ℕ) (x y : ℕ) :=
  decide ((x:ℤ)<h.a ∧ (y:ℤ)<h.g ∧ amount h t (x,y)<r)

theorem miss_reject {x y : ℕ} (hp : miss h t r x y=true) : (!check h t r) = true := by
  obtain ⟨hx,hy,he⟩ := of_decide_eq_true hp
  cases hu : check h t r with
  | false => rfl
  | true =>
    simp only [check,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hu
    exact False.elim <| he.not_ge (hu x (by omega) y (by omega))

def cross (t r : ℕ) : List Code → List (ℕ × ℕ) → Bool
  | [],[] => true
  | h::hs, (x,y)::ps => miss h t r x y && cross t r hs ps
  | _,_ => false

theorem cross_sound {hs : List Code} {ps : List (ℕ × ℕ)}
    (hc : cross t r hs ps=true) :
    (hs.all fun h => !(check h t r))=true := by
  induction hs generalizing ps with
  | nil => rfl
  | cons h hs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨x,y⟩ := p
      rw [cross,Bool.and_eq_true] at hc
      rw [List.all_cons,Bool.and_eq_true]
      exact ⟨miss_reject hc.1,ih hc.2⟩

def screen (a b : ℤ) (t r : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  cross t r ((band (mass t r/r)).filter fun h =>
    decide (a < index h ∨ (h.g=1 ∧ b < index h))) ps

theorem certificate {ps : List (ℕ × ℕ)} (hc : screen a b t r ps=true) :
    outside a b t r=true := cross_sound hc

end Broadcast.Grid.Hermite
