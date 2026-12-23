import Broadcast.Bill
/-! Count the level intersections of two discrete capped cones,
including the two checkerboard parities. -/
open Finset
noncomputable section
namespace Broadcast.Grid.Index
open Long
variable {t r : ℕ} {p q z w : ℤ}

theorem Case.short (h : Case t r p q z w) : p ≤ D t r := by
  have hr := h.hr
  have ht := h.ht
  have hp := h.hp
  have hw := h.hw
  have hz := h.hz
  have hq := h.hq
  by_contra! hl
  unfold D at hl
  let x := (t:ℤ)-r+1
  have he := h.test (x:=x) (y:=x) {(0,0)} rfl (by
    intro i j k
    have hi := k.xl; have hj := k.xu; have hk := k.yl; have hm := k.yu
    simp only [mem_singleton,Prod.mk.injEq]
    dsimp only [x] at *
    have hw' := hp.le.trans hw
    by_cases i₀ : i ≤ 0
    · by_cases j₀ : j ≤ 0
      · by_cases j₁ : j < 0
        · have h₁ := mul_le_mul_of_nonneg_right i₀ hq
          have h₂ := mul_le_mul_of_nonneg_right (show j ≤ -1 by omega) hw'
          linarith
        have hj' : j = 0 := by omega
        subst j
        by_cases i₁ : i < 0
        · have h₁ := mul_le_mul_of_nonneg_right (show i ≤ -1 by omega) hp.le
          linarith
        omega
      · by_cases i₁ : i < 0
        · have h₁ := mul_le_mul_of_nonneg_right (show i ≤ -1 by omega) hp.le
          have h₂ := mul_le_mul_of_nonneg_right (show 0 ≤ j by omega) hz
          linarith
        have hi' : i = 0 := by omega
        subst i
        have h₂ := mul_le_mul_of_nonneg_right (show 1 ≤ j by omega) hw'
        linarith
    · by_cases j₀ : j ≤ 0
      · have h₁ := mul_le_mul_of_nonneg_right (show 1 ≤ i by omega) hp.le
        have h₂ := mul_le_mul_of_nonneg_right j₀ hz
        linarith
      · have h₁ := mul_le_mul_of_nonneg_right (show 0 ≤ i by omega) hq
        have h₂ := mul_le_mul_of_nonneg_right (show 1 ≤ j by omega) hw'
        linarith)
  simp [light,beam,x,abs_eq_max_neg] at he
  omega

def lens (t r i : ℕ) (a : Pt) :=
  (diamond 0 t).filter fun x => dist x 0 ≤ t-(i+1) ∧ dist x a ≤ t-(r-i)

theorem split_cut (ht : r ≤ t) (a x : Pt) :
    cut t r a x = ∑ i ∈ range r, if dist x 0 ≤ t-(i+1) ∧ dist x a ≤ t-(r-i) then 1 else 0 := by
  have he : ((range r).filter fun i => dist x 0 ≤ t-(i+1) ∧ dist x a ≤ t-(r-i)) =
      Ico (r-capped t r x a) (capped t r x 0) := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico,capped,power]
    omega
  rw [← card_filter,he,Nat.card_Ico]
  unfold cut
  have hh : capped t r x a ≤ r := min_le_left ..
  omega

theorem sum_cut (ht : r ≤ t) (a : Pt) :
    ∑ x ∈ diamond 0 t, cut t r a x = ∑ i ∈ range r, (lens t r i a).card := by
  simp_rw [split_cut ht]
  rw [sum_comm]
  simp only [lens,card_filter]

def low (a b x : ℤ) := max (-a) (x-b)
def high (a b x : ℤ) := min a (x+b)+1
def len (a b x : ℤ) := a+b+1-max x |a-b|
def sectionBox (a b p q : ℤ) := rect (low a b p) (high a b p) (low a b q) (high a b q)

theorem lens_eq (ht : r ≤ t) (hp : p%2=q%2) {i : ℕ} (hi : i < r) :
    (lens t r i (U p q)).card =
    (sectionBox ((t:ℤ)-i-1) ((t:ℤ)-r+i) p q).card := by
  have hm (x) : x ∈ lens t r i (U p q) ↔
      twist x ∈ sectionBox ((t:ℤ)-i-1) ((t:ℤ)-r+i) p q := by
    have he := twist_dist x 0
    have hf := twist_dist x (U p q)
    rw [show twist 0=0 by simp [twist]] at he
    rw [show twist (U p q)=(p,q) from untwist _ _ hp] at hf
    have hx := valid_twist x
    simp only [lens,mem_filter,mem_diamond,sectionBox,mem_rect,low,high,hx,and_true]
    rw [← Int.ofNat_le,← Int.ofNat_le (m:=dist x 0),← Int.ofNat_le (m:=dist x (U p q)),← he,← hf]
    simp only [max_le_iff,abs_le,Prod.fst_zero,Prod.snd_zero]
    omega
  apply card_bij (fun x _ => twist x)
  · exact fun x h => (hm x).mp h
  · exact fun _ _ _ _ he => twist_inj he
  · intro u hu
    obtain ⟨x,rfl⟩ := exists_twist (mem_rect.mp hu).2.2
    exact ⟨x,(hm x).mpr hu,rfl⟩

theorem length_eq {a b x : ℤ} (hx : 0 ≤ x) : high a b x - low a b x = len a b x := by
  simp only [low,high,len,abs_eq_max_neg]; omega

theorem area_ge {a b : ℤ} (hq : 0 ≤ q) (hle : q ≤ p) (he : p%2=q%2)
    (hp : 0 ≤ len a b p) : (len a b p)^2 ≤ Long.area (sectionBox a b p q) := by
  have hl := length_eq (a:=a) (b:=b) (hq.trans hle)
  have hr := length_eq (a:=a) (b:=b) hq
  have hm : len a b p ≤ len a b q := by unfold len; omega
  unfold sectionBox
  by_cases hh : len a b p = len a b q
  · have h₁ : low a b p%2=low a b q%2 := by
      unfold low
      simp only [len,abs_eq_max_neg] at hh
      omega
    have h₂ : high a b p%2=high a b q%2 := by omega
    rw [rect_area (by omega) (by omega),hl,hr,← hh,imbalance,imbalance,h₁,h₂]
    nlinarith only [sq_nonneg (high a b q%2-low a b q%2)]
  · by_cases h₀ : len a b p = 0
    · rw [h₀,Long.area]; positivity
    have h₁ := (rect_estimate (a:=low a b p) (b:=high a b p) (c:=low a b q) (d:=high a b q)
      (by omega) (by omega)).1
    rw [hl,hr] at h₁
    exact le_trans (by nlinarith [show 1 ≤ len a b p by omega,mul_le_mul_of_nonneg_left (show len a b p+1 ≤ len a b q by omega) hp]) h₁

end Broadcast.Grid.Index
end
