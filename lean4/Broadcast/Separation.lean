import Broadcast.Overlap
/-! §5. One overlapping rectangle forces three useful separation scales. -/
namespace Broadcast.Long

/-- Choosing an axis does not reflect the half-open convention. -/
def axis (i : Bool) (p : P) := if i then p.2 else p.1

theorem axis_ext {p q : P} {i : Bool} (h : axis i p = axis i q)
    (k : axis (!i) p = axis (!i) q) : p = q := by
  cases i
  · exact Prod.ext h k
  · exact Prod.ext k h

theorem axis_parity {p : P} (hp : valid p) (i : Bool) :
    axis i p % 2 = axis (!i) p % 2 := by
  cases i
  · exact hp
  · exact Eq.symm hp

namespace Params
variable (a : Params)

theorem close_axis {p q : P} {k : ℤ} (h : close k p q) (i : Bool) :
    |axis i p - axis i q| ≤ k := by cases i; exact h.1; exact h.2

theorem axes_close {p q : P} {k : ℤ} {i : Bool}
    (h : |axis i p-axis i q| ≤ k) (h' : |axis (!i) p-axis (!i) q| ≤ k) :
    close k p q := by
  cases i
  · exact ⟨h,h'⟩
  · exact ⟨h',h⟩

theorem sig_axis (p q : P) (i : Bool) :
    a.sig p q ≤ max (a.t - |axis i p-axis i q|) 0 := by
  cases i <;> unfold sig <;> simp [axis] <;> omega

def Good (S : Finset P) (p : P) := a.loss S p < 5*a.D*a.r

def Regular (S : Finset P) (p : P) :=
  ∀ q ∈ S, close a.W p q → a.Good S q

theorem separation {S : Finset P} {p q : P} (hp : a.Good S p) (hq : q ∈ S)
    (hn : p ≠ q) (i : Bool) {K L : ℤ}
    (hk : K ≤ a.D) (hl : 0 < L) (hc : 5*a.D*a.r < (a.D-K)*(L+1))
    (hx : |axis i p-axis i q| ≤ K) :
    a.D-L ≤ |axis (!i) p-axis (!i) q| := by
  by_contra! hy
  have h2 : |axis (!i) p-axis (!i) q| ≤ a.D := by omega
  have ho : (a.D-|axis i p-axis i q|)*(a.D-|axis (!i) p-axis (!i) q|)-1 ≤ a.loss S p := by
    cases i
    · exact a.overlap hq hn (hx.trans hk) h2
    · rw [mul_comm]
      exact a.overlap hq hn h2 (hx.trans hk)
  have he := mul_le_mul (sub_le_sub_left hx a.D)
    (show L+1 ≤ a.D-|axis (!i) p-axis (!i) q| by omega)
    (by omega) (sub_nonneg.mpr (hx.trans hk))
  unfold Good at hp
  omega

theorem sep_W {S : Finset P} {p q : P} (hp : a.Good S p) (hq : q ∈ S) (hn : p ≠ q)
    {i : Bool} (h : |axis i p-axis i q| ≤ a.W) :
    a.D-16*a.r ≤ |axis (!i) p-axis (!i) q| := by
  have := a.hd
  have := a.hr
  unfold W at h
  refine a.separation hp hq hn i (by omega : a.D/2+14*a.r ≤ a.D) (by omega) ?_ h
  have hp' : 5*a.D < (a.D-(a.D/2+14*a.r))*16 := by omega
  linarith only [mul_lt_mul_of_pos_right hp' (show 0 < a.r by omega), (show 0 ≤ a.D-(a.D/2+14*a.r) by omega)]

theorem sep_ray {S : Finset P} {p q : P} (hp : a.Good S p) (hq : q ∈ S) (hn : p ≠ q)
    {i : Bool} (h : |axis i p-axis i q| ≤ a.r/2) :
    a.D-(5*a.r+a.r/10) ≤ |axis (!i) p-axis (!i) q| := by
  have := a.hd
  have := a.hr
  have hK : a.r/2 ≤ a.D := by omega
  refine a.separation hp hq hn i hK (by omega) ?_ h
  have hq' : 100*a.D < (2*a.D-a.r)*51 := by omega
  have hh := mul_lt_mul_of_pos_right hq' (show 0 < a.r by omega)
  have hl' := mul_le_mul_of_nonneg_right (show 2*a.D-a.r ≤ 2*(a.D-a.r/2) by omega)
    (show 0 ≤ 51*a.r by omega)
  have hr' := mul_le_mul_of_nonneg_left (show 51*a.r ≤ 10*(5*a.r+a.r/10+1) by omega)
    (show 0 ≤ 2*(a.D-a.r/2) by omega)
  linarith only [hh,hl',hr']

theorem sep_corner {S : Finset P} {p q : P} (hp : a.Good S p) (hq : q ∈ S) (hn : p ≠ q)
    {i : Bool} (h : |axis i p-axis i q| ≤ a.D/2+a.r) :
    a.D-11*a.r ≤ |axis (!i) p-axis (!i) q| := by
  have := a.hd
  have := a.hr
  refine a.separation hp hq hn i (by omega : a.D/2+a.r ≤ a.D) (by omega) ?_ h
  have hp' : 5*a.D < (a.D-(a.D/2+a.r))*11 := by omega
  linarith only [mul_lt_mul_of_pos_right hp' (show 0 < a.r by omega), (show 0 ≤ a.D-(a.D/2+a.r) by omega)]

theorem W_lt : a.W < a.D-16*a.r := by
  have := a.hd
  have := a.hr
  unfold W
  omega

theorem unique {S : Finset P} {p q : P} (hp : a.Good S p) (hq : q ∈ S)
    (h : close a.W p q) : p = q := by
  by_contra hn
  exact (a.W_lt.trans_le (a.sep_W hp hq hn (close_axis h false))).not_ge h.2

end Params
end Broadcast.Long
