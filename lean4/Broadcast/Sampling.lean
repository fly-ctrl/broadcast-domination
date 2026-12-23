import Broadcast.Pixel
import Broadcast.LongGrid
/-! Scale a finite plane window onto the parity grid, overestimating
the strength by at most 3 and underestimating the demand by less than 1. -/

open Filter Topology Finset
noncomputable section
namespace Broadcast.Plane

theorem sample_mem {L n r : ℝ} (hL : 0 < L) (hn : 0 ≤ n) (hr : 0 ≤ r)
    {p : Grid.Pt} (hp : p ∈ Grid.box (⌊L*n⌋₊+14*⌊L*r⌋₊)) :
    sample L p ∈ square (n+14*r) := by
  rw [Grid.mem_box] at hp
  have ht : (((⌊L*n⌋₊+14*⌊L*r⌋₊:ℕ):ℤ):ℝ) ≤ (n+14*r)*L := by
    push_cast
    linarith only [Nat.floor_le (mul_nonneg hL.le hn),Nat.floor_le (mul_nonneg hL.le hr)]
  have h {x : ℤ} (hx : -((⌊L*n⌋₊+14*⌊L*r⌋₊:ℕ):ℤ) ≤ x ∧ x < ((⌊L*n⌋₊+14*⌊L*r⌋₊:ℕ):ℤ)) :
      -(n+14*r) ≤ (x:ℝ)/L ∧ (x:ℝ)/L < n+14*r := by
    have hl := (Int.cast_le (R := ℝ)).mpr hx.1
    have hu := (Int.cast_lt (R := ℝ)).mpr hx.2
    rw [Int.cast_neg] at hl
    rw [le_div_iff₀ hL,div_lt_iff₀ hL]
    constructor <;> linarith only [hl,hu,ht]
  exact square_mem.mpr ⟨h hp.1,h hp.2⟩

theorem pixel_cover {L n r t : ℝ} (hL : 0 < L) (hn : 0 ≤ n) (hr : 0 ≤ r)
    {S : Finset Pt} (hi : Set.InjOn (pixel L) (S : Set Pt))
    (hc : ∀ p ∈ square (n+14*r), r ≤ ∑ q ∈ S, power t p q)
    (p : Grid.Pt) (hp : p ∈ Grid.box (⌊L*n⌋₊+14*⌊L*r⌋₊)) :
    ⌊L*r⌋₊ ≤ ∑ q ∈ S.image (pixel L), Grid.power (⌈L*t⌉₊+2) p q := by
  rw [sum_image hi]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum]
  have h := mul_le_mul_of_nonneg_left (hc _ (sample_mem hL hn hr hp)) hL.le
  rw [mul_sum] at h
  exact (Nat.floor_le (mul_nonneg hL.le hr)).trans (h.trans (sum_le_sum fun q _ => pixel_power hL p q))

theorem scaled_params {L t r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hd : 80*r ≤ 2*t-r) (hm : 2 ≤ L*r) :
    2 ≤ ⌊L*r⌋₊ ∧ 80*(⌊L*r⌋₊:ℤ) ≤ 2*↑(⌈L*t⌉₊+2:ℕ)-↑⌊L*r⌋₊ := by
  refine ⟨Nat.le_floor (by simpa using hm),?_⟩
  apply (Int.cast_le (R := ℝ)).mp
  push_cast
  linarith only [Nat.floor_le (mul_nonneg hL.le hr.le),Nat.le_ceil (L*t),mul_le_mul_of_nonneg_left hd hL.le]

theorem scaled_den {L t r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hd : 80*r ≤ 2*t-r) (hm : 2 ≤ L*r) :
    (2*↑(⌈L*t⌉₊+2:ℕ)-(⌊L*r⌋₊:ℝ))^2 + (Grid.F ⌊L*r⌋₊:ℝ) ≤
      (L*(2*t-r)+7)^2 + (L*r)^2/4 := by
  have ht : 0 < t := by linarith
  obtain ⟨hs,hb⟩ := scaled_params hL hr hd hm
  have hi := (Int.cast_le (R := ℝ)).mpr hb
  have hf := (Grid.params _ _ hs hb).F_upper
  simp only [Grid.params,Int.toNat_natCast] at hf
  have hf' : 4*(Grid.F ⌊L*r⌋₊:ℝ) ≤ (⌊L*r⌋₊:ℝ)^2 := by exact_mod_cast hf
  have he := Nat.floor_le (mul_nonneg hL.le hr.le)
  apply add_le_add
  · push_cast at hi ⊢
    apply pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) ⌊L*r⌋₊])
    linarith only [Nat.lt_floor_add_one (L*r),Nat.ceil_lt_add_one (mul_nonneg hL.le ht.le)]
  · linarith only [hf',pow_le_pow_left₀ (Nat.cast_nonneg _) he 2]

theorem sample_bound {L n r t : ℝ} (hL : 0 < L) (hn : 0 ≤ n) (hr : 0 < r)
    (hd : 80*r ≤ 2*t-r) (hm : 2 ≤ L*r) {S : Finset Pt}
    (hi : Set.InjOn (pixel L) (S : Set Pt))
    (hc : ∀ p ∈ square (n+14*r), r ≤ ∑ q ∈ S, power t p q) :
    8*(⌊L*n⌋₊:ℝ)^2 ≤ S.card*((L*(2*t-r)+7)^2+(L*r)^2/4) := by
  obtain ⟨hs,hb⟩ := scaled_params hL hr hd hm
  have hw := Grid.long_window hs hb (pixel_cover hL hn hr.le hi hc)
  rw [Grid.box_card,card_image_of_injOn hi] at hw
  have hw' := (Int.cast_le (R := ℝ)).mpr hw
  apply le_trans _ (mul_le_mul_of_nonneg_left (scaled_den hL hr hd hm)
    (Nat.cast_nonneg S.card))
  push_cast at hw' ⊢
  linarith only [hw']

end Broadcast.Plane
end
