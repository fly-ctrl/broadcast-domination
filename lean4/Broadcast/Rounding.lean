import Broadcast.Orient
/-! Total, computable nearest coprime rounding. The certificate of
optimality quantifies over all integers, including negative choices. -/
namespace Broadcast.Grid.Index
variable {a b d m x y : ℤ}

def Nearest (a d m x : ℤ) : Prop :=
  Int.gcd x m = 1 ∧ ∀ y : ℤ, Int.gcd y m = 1 → |a-d*x| ≤ |a-d*y|

def pick (a d m : ℤ) : List ℤ → ℤ
  | [] => 1
  | u::us =>
    let v := pick a d m us
    if Int.gcd u m = 1 ∧ (a-d*u).natAbs ≤ (a-d*v).natAbs then u else v

def choose (a d m : ℤ) : ℤ := pick a d m (inner (a-|a-d|) (a+|a-d|) d)

theorem pick_spec (a d m : ℤ) (l : List ℤ) :
    Int.gcd (pick a d m l) m=1 ∧ |a-d*pick a d m l| ≤ |a-d| ∧
    ∀ y ∈ l, Int.gcd y m=1 → |a-d*pick a d m l| ≤ |a-d*y| := by
  induction l with
  | nil => simp [pick]
  | cons u us ih =>
    rw [pick]
    split
    next h =>
      have he : |a-d*u| ≤ |a-d*pick a d m us| := by
        simpa using Int.ofNat_le.mpr h.2
      refine ⟨h.1,he.trans ih.2.1,?_⟩
      intro y hy hg
      rcases List.mem_cons.mp hy with rfl|hh
      · exact le_rfl
      · exact he.trans (ih.2.2 y hh hg)
    next h =>
      refine ⟨ih.1,ih.2.1,?_⟩
      intro y hy hg
      rcases List.mem_cons.mp hy with rfl|hh
      · have ha := le_of_not_ge (fun hh => h ⟨hg,hh⟩)
        simpa using Int.ofNat_le.mpr ha
      · exact ih.2.2 y hh hg

theorem chosen (a m : ℤ) (hd : 0 < d) : Nearest a d m (choose a d m) := by
  unfold choose
  obtain ⟨hc,hl,he⟩ := pick_spec a d m (inner (a-|a-d|) (a+|a-d|) d)
  refine ⟨hc,?_⟩
  intro y hy
  rcases le_total |a-d| |a-d*y| with h|h
  · exact hl.trans h
  rw [abs_le,mul_comm d y] at h
  exact he y (inner_mem hd (by omega) (by omega)) hy

theorem Nearest.sq (h : Nearest a d m x) (hy : Int.gcd y m=1) : (a-d*x)^2 ≤ (a-d*y)^2 :=
  sq_le_sq.mpr (h.2 y hy)

theorem Nearest.tie (h : Nearest a d m x) (hy : Nearest a d m y) : (a-d*x)^2 = (a-d*y)^2 :=
  (h.sq hy.1).antisymm (hy.sq h.1)

theorem round16 (a : ℤ) : Nearest a 16 1 ((a+8)/16) := by
  refine ⟨Int.gcd_one_right _,fun y _ => ?_⟩
  by_cases he : y=(a+8)/16
  · rw [he]
  rw [abs_eq_max_neg,abs_eq_max_neg]; omega

theorem gcd_shift (x y k : ℤ) : Int.gcd x (y+k*x)=1 ↔ Int.gcd x y=1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one,← Int.isCoprime_iff_gcd_eq_one]
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a+b*k,b,by linarith only [h]⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a-b*k,b,by linarith only [h]⟩

theorem gcd_slip (x y k : ℤ) : Int.gcd (x+k*y) y=1 ↔ Int.gcd x y=1 := by
  rw [Int.gcd_comm,gcd_shift,Int.gcd_comm]

end Broadcast.Grid.Index
