import Broadcast.Plane

/-! An alternative transfer for the plane part of Theorem A.
Quantize only a finite outer window. Distinct centers stay distinct
at all sufficiently fine resolutions for this particular window. -/
open Filter Topology Finset
noncomputable section
namespace Broadcast.Plane

def pixel (L : ℝ) (p : Pt) : Grid.Pt := (⌊L*p.1⌋,⌊L*p.2⌋)
def sample (L : ℝ) (p : Grid.Pt) : Pt := (p.1/L,p.2/L)

theorem distinguish {x y : ℝ} (h : x ≠ y) :
    ∀ᶠ L : ℝ in atTop, ⌊L*x⌋ ≠ ⌊L*y⌋ := by
  have k : Tendsto (fun L : ℝ => L*|x-y|) atTop atTop :=
    tendsto_id.atTop_mul_const (abs_pos.mpr (sub_ne_zero.mpr h))
  filter_upwards [k.eventually (eventually_ge_atTop 1), eventually_ge_atTop 0] with L hL hl
  intro he
  have h₁ := Int.lt_floor_add_one (L*x)
  have h₂ := Int.floor_le (L*x)
  rw [he] at h₁ h₂
  have h₃ := Int.lt_floor_add_one (L*y)
  have h₄ := Int.floor_le (L*y)
  rw [← abs_of_nonneg hl, ← abs_mul, mul_sub] at hL
  exact hL.not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem separate_pixels (S : Finset Pt) :
    ∀ᶠ L : ℝ in atTop, Set.InjOn (pixel L) (S : Set Pt) := by
  suffices h : ∀ᶠ L : ℝ in atTop, ∀ p ∈ S, ∀ q ∈ S, pixel L p = pixel L q → p = q from
    h.mono fun _ h _ hp _ hq => h _ hp _ hq
  rw [eventually_all_finset]
  intro p _
  rw [eventually_all_finset]
  intro q _
  by_cases hx : p.1 = q.1
  · by_cases hy : p.2 = q.2
    · exact Eventually.of_forall fun _ _ => Prod.ext hx hy
    · exact (distinguish hy).mono fun _ h he => False.elim (h (congrArg Prod.snd he))
  · exact (distinguish hx).mono fun _ h he => False.elim (h (congrArg Prod.fst he))

theorem round_error {L : ℝ} (hL : 0 < L) (x : ℤ) (y : ℝ) :
    ((x-⌊L*y⌋).natAbs : ℝ) ≤ L * |x/L-y| + 1 := by
  have h₁ := Int.floor_le (L*y)
  have h₂ := Int.lt_floor_add_one (L*y)
  rw [← abs_of_pos hL,← abs_mul, abs_of_pos hL, mul_sub,mul_div_cancel₀ _ hL.ne']
  simp
  rw [abs_le]
  constructor <;> linarith [le_abs_self ((x:ℝ)-L*y),neg_le_abs ((x:ℝ)-L*y)]

theorem pixel_power {L t : ℝ} (hL : 0 < L) (p : Grid.Pt) (q : Pt) :
    L * power t (sample L p) q ≤
      (Grid.power (⌈L*t⌉₊+2) p (pixel L q) : ℝ) := by
  have hd : (Grid.dist p (pixel L q) : ℝ) ≤ L * dist (sample L p) q + 2 := by
    unfold Grid.dist dist
    rw [Nat.cast_add,mul_add]
    dsimp [sample,pixel]
    linarith only [round_error hL p.1 q.1,round_error hL p.2 q.2]
  have hs : (↑(⌈L*t⌉₊+2:ℕ):ℝ) ≤
      (Grid.power (⌈L*t⌉₊+2) p (pixel L q):ℝ) + Grid.dist p (pixel L q) := by
    exact_mod_cast (show ⌈L*t⌉₊+2 ≤ Grid.power (⌈L*t⌉₊+2) p (pixel L q) + Grid.dist p (pixel L q)
      by unfold Grid.power; omega)
  push_cast at hs
  rw [power,mul_max_of_nonneg _ _ hL.le,mul_zero,mul_sub]
  exact max_le (by linarith only [hd,hs,Nat.le_ceil (L*t)]) (by positivity)

end Broadcast.Plane
end
