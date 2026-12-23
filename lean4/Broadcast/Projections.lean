import Broadcast.RayArea
/-! The remaining necessary projection, and the complete reduction.
The probe uses x = p-t, with the y parity fixed by that choice. -/
open Finset
namespace Broadcast.Grid.Index
variable {t r : ℕ} {p q z w : ℤ}
namespace Large
variable (h : Large t r p q z w)
include h

theorem half (hw : D t r < w) :
    (r:ℤ) ≤ 2*t-w + remn (2*t) (2*q+w) + remn (2*t) (2*p+z) := by
  let x := p-(t:ℤ)
  let y := w/2+(x-w/2)%2
  have he : x%2=y%2 := by unfold y; omega
  have hb : w-2 ≤ 2*y ∧ 2*y ≤ w+2 := by unfold y; omega
  have hp := h.third'
  have hv := h.height
  have hz := h.hz; have hl := h.lt; have hq := h.hq
  have h₀ := h.dmin
  have hpar : (q-(t:ℤ))%2=y%2 := by have := h.hpq; unfold x at he; omega
  have hs := h.test {(0,0),(0,1),(-1,0),(1,1),(-1,1)} he (by
    intro i j k
    have b₁ := k.NW h.toNormal (-2) 0 (by unfold x; linarith)
    have b₂ := k.SE h.toNormal 1 0 (by unfold x; linarith)
    have b₃ := k.SE h.toNormal 2 1 (by unfold x; linarith)
    have b₄ := k.NE h.toNormal 0 2 (by linarith)
    have b₅ := k.SW h.toNormal 0 (-1) (by linarith)
    have b₆ : i ≠ -1 ∨ j < 2 := by
      rcases h.screen hw with ha|ha
      · have := k.NW h.toNormal (-1) 2 (by unfold x; linarith); omega
      · have hy : y+t ≤ 2*w-q := by omega
        have := k.NE h.toNormal (-1) 2 (by linarith); omega
    simp only [mem_insert,mem_singleton,Prod.mk.injEq]
    omega)
  norm_num [sum_insert,light] at hs
  have h₁ : beam t x y 0 0 ≤ remn t y := beam_le (by omega)
  have h₂ : beam t x y (-z) w ≤ remn t (w-y) := beam_le (by omega)
  have h₃ : beam t x y (-p) (-q) ≤ remn t (q+y) := beam_le (by omega)
  have h₄ : beam t x y (p-z) (q+w) ≤ remn t (q+w-y) := beam_le (by omega)
  have h₅ : beam t x y (-p-z) (-q+w) ≤ remn (2*t) (2*p+z) := by
    apply le_trans (beam_le (d:=x+p+z) (by omega))
    unfold remn x; omega
  have ha : remn t y + remn t (w-y) = 2*(t:ℤ)-w := by unfold remn; omega
  have hc : remn t (q+y) + remn t (q+w-y) = remn (2*t) (2*q+w) := by unfold remn; omega
  linarith only [hs,h₁,h₂,h₃,h₄,h₅,ha,hc]

theorem vertical (hw : D t r < w) : 2*(q+w) ≤ C t r := by
  have he := h.half hw
  have ha := h.one
  unfold remn at he
  unfold D at hw
  unfold C at ha ⊢
  by_cases h₀ : 2*p+z < 2*t
  · have := h.two hw h₀; omega
  · omega

end Large

def Project (t r : ℕ) (p q z w : ℤ) :=
  p+q+z+w ≤ C t r ∧ (D t r < w → 2*p+w ≤ C t r ∧ 2*(q+w) ≤ C t r)

theorem Large.project (h : Large t r p q z w) : Project t r p q z w := by
  refine ⟨?_,fun hw => ⟨h.first hw,h.vertical hw⟩⟩
  rcases le_or_gt p (t:ℤ) with hp|hp
  · exact h.short_sum h.hd hp h.third' (h.big.square h.ht) h.vertical
  · exact (h.long_sum h.hd hp).2

theorem high_of_threshold {m : ℤ} (h : Range t r) (ht : 64 ≤ t) (he : Threshold t r m) :
    High t r m := by
  let f := (t:ℤ)-r
  have ht' := h.ht
  have ha := mul_nonneg (show 0 ≤ (t:ℤ)-64 by omega) (show 0 ≤ (t:ℤ)+62 by omega)
  have hb := mul_nonneg (show 0 ≤ f by unfold f; omega) (show 0 ≤ 22*(t:ℤ)-7*f-42 by unfold f; omega)
  dsimp [f] at hb
  unfold Threshold C at he
  unfold High D
  linarith only [he,ha,hb]

theorem Case.projections (h : Case t r p q z w) (ht : 64 ≤ t) (hd : (D t r)^2 < H p q z w)
    (he : Threshold t r (H p q z w)) : Project t r p q z w :=
  Large.project ⟨h,by omega,hd,high_of_threshold h.toRange ht he,h.third ht he⟩

end Broadcast.Grid.Index
