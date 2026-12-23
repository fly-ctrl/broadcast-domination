import Broadcast.SecondI
/-! The displacement by one. -/
namespace Broadcast.Grid.Index
variable {t r : ℕ}

def third (t r : ℕ) := form (M t r+1-2*Iₛ t r) (M t r+1-4*Iₛ t r)
  (2*Iₛ t r) (4*Iₛ t r-2)

theorem third_parity (M i : ℤ) : Parity (M+1-2*i) (M+1-4*i) (2*i) (4*i-2) := by
  constructor <;> omega

theorem third_eligible (M i : ℤ) : Eligible (M+1-2*i) (M+1-4*i) (2*i) (4*i-2) := by
  left
  rw [show (M+1-2*i-(M+1-4*i))/2=i by omega,show (4*i-2+2*i)/2= -1+3*i by omega,
    gcd_shift,Int.gcd_neg,Int.gcd_one_right]

theorem Range.large_third (h : Range t r) (ht : 64 ≤ t)
    (he : e t r=0) (h₁ : S₁ t r ≤ S₃ t r) : Covers t r (third t r) := by
  have hm : C t r=2*M t r := by rw [recombine,he,add_zero]
  have hu : 64*S₃ t r ≤ 9*(C t r)^2 := by
    have hc := h.cpos
    have hh : 0 ≤ M t r := by omega
    rw [hm,S₃]
    linarith only [third_loss he (Iₛ t r),hh,sq_nonneg (3*M t r+5-16*Iₛ t r)]
  have hv := h.ratio_I ht (by linarith only [h₁,hu])
  have hc := h.cmin
  have ha : (192:ℝ) ≤ C t r := by exact_mod_cast (show 192 ≤ C t r by omega)
  have hb : 13*(C t r:ℝ) < 40*t := by exact_mod_cast hv
  have hd : 3*(t:ℝ) ≤ C t r := by exact_mod_cast hc
  have hf : (C t r:ℝ)=2*M t r := by exact_mod_cast hm
  have hg : -8 ≤ 3*(M t r:ℝ)+5-16*Iₛ t r ∧ 3*(M t r:ℝ)+5-16*Iₛ t r ≤ 7 := by
    exact_mod_cast (show -8 ≤ 3*M t r+5-16*Iₛ t r ∧ 3*M t r+5-16*Iₛ t r ≤ 7 by unfold Iₛ; omega)
  have hr : (r:ℝ)=4*t-(C t r:ℝ) := by exact_mod_cast r_eq t r
  apply (third_parity _ _).of_served
  have hk := Plane.box_I (C:=C t r) (p:=(M t r:ℝ)+1-2*Iₛ t r) (t:=t) (h:=1)
    (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩) (by norm_num) (by linarith)
    (by linarith) (by linarith)
  push_cast
  rw [hr]
  convert hk using 3 <;> linarith only [hf]

theorem small_third (h : smallThree t r) : Covers t r (third t r) := by
  obtain ⟨rfl,ht⟩ := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact nine_12_11_8
  · exact nine_20_19_12
  · exact nine_28_27_16
  · exact nine_32_31_18
  · exact nine_36_35_20
  · exact nine_42_40_24
  · exact nine_52_49_30
  · exact nine_56_53_32

theorem attain_S₃ (h : Range t r) (hn : ¬oddEight t r)
    (h₁ : S₁ t r < S₃ t r) (h₂ : S₂ t r < S₃ t r) :
    ∃ T, Standard T ∧ Covers t r T ∧ density T = 2/(S₃ t r:ℝ) := by
  have hp : 0 < S₃ t r := (lt_of_lt_of_le (by have := h.dpos; positivity) (safe₁ h.hr t)).trans h₁
  have he : e t r=0 := by
    rcases even_or_odd t r with hh|hh
    · exact hh
    · simp [S₃,thirdScore,hh] at hp
  have hc : Covers t r (third t r) := by
    rcases lt_or_ge t 64 with ht|ht
    · exact small_third (((h.finite ht).2.resolve_left hn).2 h₁ h₂)
    · exact h.large_third ht he h₁.le
  have hh : S₃ t r = H (M t r+1-2*Iₛ t r) (M t r+1-4*Iₛ t r)
      (2*Iₛ t r) (4*Iₛ t r-2) := by rw [S₃,thirdScore,if_neg (by omega)]; rfl
  rw [hh] at hp ⊢
  exact realizer (third_parity ..) hp (third_eligible ..) hc

end Broadcast.Grid.Index
