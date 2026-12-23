import Broadcast.GridPair
/-! Section 1. Use integers even for the determinant polynomials,
to avoid any implicit truncation in the subtraction operations. -/
namespace Broadcast.Grid.Index

def C (t r : ℕ) : ℤ := 4*(t:ℤ)-r
def D (t r : ℕ) : ℤ := 2*(t:ℤ)-r
def M (t r : ℕ) := C t r / 2
def e (t r : ℕ) := C t r % 2
def N (t r : ℕ) := M t r + 2*e t r
def d (t r : ℕ) := (3*N t r + 8)/16
def J (t r : ℕ) := (3*M t r + e t r + 4)/8
def L (t r : ℕ) := 3*M t r + e t r - 4*J t r
def H₁ (t r : ℕ) := (D t r)^2 + (F r:ℤ)
def H₂ (t r : ℕ) := 6*N t r*d t r - 16*(d t r)^2-2*e t r*(M t r+1)
def H₃ (t r : ℕ) := J t r * L t r
def best (t r : ℕ) := max (H₁ t r) (H₂ t r)
def Strict (t r : ℕ) := best t r < H₃ t r
instance (t r : ℕ) : Decidable (Strict t r) := inferInstanceAs (Decidable (best t r < H₃ t r))

structure Range (t r : ℕ) : Prop where
  lower : 3 ≤ t
  hr : 2 ≤ r
  ht : r ≤ t

variable {r t : ℕ}

theorem even_or_odd (t r : ℕ) : e t r = 0 ∨ e t r = 1 := by unfold e; omega
theorem recombine (t r : ℕ) : C t r = 2*M t r + e t r := by unfold M e; omega
theorem D_eq (t r : ℕ) : D t r = C t r - 2*t := by unfold D C; omega
theorem r_eq (t r : ℕ) : (r:ℤ) = 4*t - C t r := by unfold C; omega
theorem parity (t r : ℕ) : (r:ℤ) % 2 = e t r := by unfold e C; omega

theorem rounding (t r : ℕ) : -8 ≤ 3*N t r-16*d t r ∧ 3*N t r-16*d t r ≤ 7 := by
  unfold d; omega
theorem roundJ (t r : ℕ) : -4 ≤ 3*M t r+e t r-8*J t r ∧ 3*M t r+e t r-8*J t r ≤ 3 := by
  unfold J; omega

theorem loss₂ (t r : ℕ) :
    64*H₂ t r = 9*(C t r)^2 - 10*C t r*e t r + 17*e t r -
      4*(3*N t r-16*d t r)^2 := by
  unfold H₂
  rw [recombine t r]
  unfold N
  rcases even_or_odd t r with he|he <;> rw [he] <;> ring

theorem loss₃ (t r : ℕ) :
    64*H₃ t r = (3*C t r-e t r)^2 - 4*(3*M t r+e t r-8*J t r)^2 := by
  unfold H₃ L
  rw [recombine t r]
  ring

theorem F_loss (hr : 2 ≤ r) : (r:ℤ)^2 - 2*r - 4 ≤ 4*(F r:ℤ) ∧ 4*(F r:ℤ) ≤ (r:ℤ)^2 := by
  have hn : 1 ≤ (r/2)^2 := by
    have hl : 1 ≤ r/2 := by omega
    nlinarith
  let m := ((r/2:ℕ):ℤ)
  have he : (F r:ℤ) = m^2 ∨ (F r:ℤ) = m^2-1 := by
    unfold F; dsimp; split
    · left; simp only [Int.natCast_pow,m]
    · right; rw [Int.natCast_sub hn]; simp [m]
  have h₀ : (r:ℤ) = 2*m ∨ (r:ℤ) = 2*m+1 := by dsimp [m]; omega
  have hp : 0 ≤ m := by dsimp [m]; omega
  rcases h₀ with h|h <;> rcases he with hh|hh <;> rw [h,hh] <;> constructor <;> linarith

namespace Range
variable (h : Range t r)
include h

theorem cmin : 3*(t:ℤ) ≤ C t r := by unfold C; have := h.ht; omega
theorem cmax : C t r ≤ 4*t - 2 := by unfold C; have := h.hr; omega
theorem dmin : (t:ℤ) ≤ D t r := by unfold D; have := h.ht; omega
theorem dpos : 0 < D t r := by have := h.lower; have := h.dmin; omega
theorem cpos : 9 ≤ C t r := by have := h.lower; have := h.cmin; omega
theorem Lpos : 0 < L t r := by have := h.cpos; unfold L J M e; omega
theorem Jpos : 2 ≤ J t r := by have := h.cpos; unfold J M e; omega
theorem positive : 0 < best t r :=
  lt_of_lt_of_le (by unfold H₁; have := h.dpos; positivity) (le_max_left ..)
theorem pos₃ : 0 < H₃ t r := mul_pos (lt_of_lt_of_le (by decide : (0:ℤ)<2) h.Jpos) h.Lpos

theorem upper₂ : 64*H₂ t r ≤ 9*(C t r)^2 := by
  rw [loss₂]
  rcases even_or_odd t r with he|he <;> rw [he] <;>
    linarith [sq_nonneg (3*N t r-16*d t r),h.cpos]
theorem upper₃ : 64*H₃ t r ≤ 9*(C t r)^2 := by
  rw [loss₃]
  rcases even_or_odd t r with he|he <;> rw [he] <;>
    linarith [sq_nonneg (3*M t r-8*J t r),sq_nonneg (3*M t r+1-8*J t r),h.cpos]

theorem large_ratio (hc : 48 ≤ C t r) (h₀ : 64*H₁ t r ≤ 9*(C t r)^2) :
    13*C t r < 40*t := by
  by_contra! hh
  have he := (F_loss h.hr).1
  have ha := mul_nonneg (show 0 ≤ 13*C t r-40*t by omega)
    (show 0 ≤ 17*C t r-40*t by omega)
  have hb := mul_nonneg (show 0 ≤ C t r-48 by omega) (show 0 ≤ 7*C t r+96 by omega)
  rw [H₁,D_eq] at h₀
  rw [r_eq t r] at he
  linarith only [ha,hb,he,h₀,hh]

end Range
end Broadcast.Grid.Index
