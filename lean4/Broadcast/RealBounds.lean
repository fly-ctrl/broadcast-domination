import Broadcast.RectLower
/-! Section 15 with the paper's real quotients, integer floor and ceiling.
In particular the final subtraction is in ℤ and cannot truncate at zero. -/
namespace Broadcast.Board
variable {m n : ℕ}

theorem lower_ceil (hm : 8≤m) (hn : 8≤n) :
    ⌈(30*(m:ℝ)*n+27*m+27*n+24)/170⌉ ≤ (gamma 3 3 m n:ℤ) := by
  have hh := lower_C hm hn
  have h : 30*m*n+27*m+27*n+24 ≤ gamma 3 3 m n*170 := by omega
  rw [Int.ceil_le,div_le_iff₀ (by norm_num),Int.cast_natCast]
  exact_mod_cast h

theorem upper_floor (hm : 16≤m) (hn : 16≤n) :
    (gamma 3 3 m n:ℤ) ≤ ⌊(3*(m:ℝ)*n+6*m+6*n)/17⌋ - 2 := by
  have hh := upper_C hm hn
  have h : (gamma 3 3 m n + 2)*17 ≤ 3*m*n+6*m+6*n := by omega
  rw [le_sub_iff_add_le,Int.le_floor,le_div_iff₀ (by norm_num)]
  exact_mod_cast h

theorem rectangles_real (hm : 16≤m) (hn : 16≤n) :
    ⌈(30*(m:ℝ)*n+27*m+27*n+24)/170⌉ ≤ (gamma 3 3 m n:ℤ) ∧
    (gamma 3 3 m n:ℤ) ≤ ⌊(3*(m:ℝ)*n+6*m+6*n)/17⌋ - 2 :=
  ⟨lower_ceil (by omega) (by omega),upper_floor hm hn⟩

end Broadcast.Board
