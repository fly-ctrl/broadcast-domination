import Broadcast.ClassesI
/-! Section 29 and the three parts of Figure 7. Equality of the two
integer scores outside the winning classes concerns these constructions
only. It makes no assertion of unrestricted optimality. -/
noncomputable section
namespace Broadcast.Grid.Index
open Finset
variable {t r : ℕ}

theorem score_tie (hc : ¬Class (C t r)) : H₃ t r = H₂ t r := by
  obtain ⟨he,ha,hb⟩ := class_small_residual hc
  have h₂ := loss₂ t r
  have h₃ := loss₃ t r
  have hh := roundJ t r
  rw [N,he] at h₂
  rw [he] at h₃
  have heq : 3*M t r-8*J t r=3*M t r-16*d t r ∨
      3*M t r-8*J t r= -(3*M t r-16*d t r) := by omega
  rcases heq with h|h
  · rw [add_zero,h] at h₃
    linarith only [h₂,h₃]
  · rw [add_zero,h,neg_sq] at h₃
    linarith only [h₂,h₃]

theorem score_win (hc : 20<C t r) : H₂ t r < H₃ t r ↔ Class (C t r) := by
  refine ⟨fun h => ?_,win₂ hc⟩
  by_contra hh
  exact h.ne (score_tie hh).symm

def winners (f : ℕ) := (range 64).filter fun a : ℕ => Class (3*(a:ℤ)+f)

theorem winners_card (f : ℕ) : (winners f).card=46 := by
  have he : winners f=winners (f%32) := by
    ext i
    simp only [winners,mem_filter]
    exact and_congr_right fun _ => class_periodic _ _ (by omega)
  have hc : ∀ i : Fin 32, (winners i).card=46 := by decide +kernel
  rw [he];exact hc ⟨_,Nat.mod_lt _ (by decide)⟩

theorem winners_subset (f : ℕ) : winners f ⊆ excluded f := by
  intro i hi
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,?_⟩
  generalize 3*(i:ℤ)+f=c at *
  unfold Survives
  dsimp
  rintro ⟨he,hl,hu,_⟩
  unfold Class at hc
  by_cases hh : 3*c/32 < (3*(c/2)+8)/16 <;> omega

theorem split_counts (f : ℕ) :
    (winners f).card=46 ∧
    (excluded f \ winners f).card=(if f%3=0 then 10 else 6) ∧
    (range 64 \ excluded f).card=(if f%3=0 then 8 else 12) := by
  rw [card_sdiff_of_subset (winners_subset f),
    card_sdiff_of_subset (show excluded f ⊆ range 64 from filter_subset _ _),
    winners_card,excluded_card,card_range]
  split <;> decide

theorem miss_gap (h : Range t r) (hl : H₁ t r < H₂ t r) (ht : 17 ≤ t)
    (hc : ¬Class (C t r)) (hn : ¬Survives (C t r)) :
    deltaLat t r < deltaStandard t r := by
  rw [exact_G h.lower h.hr h.ht,exact_I h.lower h.hr h.ht,max_eq_right hl.le]
  exact div_lt_div_of_pos_left (by norm_num) (by exact_mod_cast h.target_pos)
    (by exact_mod_cast misses h hl ht hc hn)

theorem survivor (h : Range t r) (hl : H₁ t r < H₂ t r) (ht : 17 ≤ t)
    (hs : Survives (C t r)) :
    deltaStandard t r = deltaLat t r ∧
    ∃ T, Standard T ∧ Covers t r T ∧ density T=deltaLat t r := by
  obtain ⟨T,hu,hc,hd⟩ := (class_result h hl ht).1 hs
  obtain ⟨_,hv,hw,he⟩ := attain_I h
  rw [← exact_I h.lower h.hr h.ht] at he
  exact ⟨le_antisymm ((standard_le hu hc).trans hd.le) ((grid_lat_le hv.single hw).trans he.le),
    _,hu,hc,hd⟩

theorem split_classes (h : Range t r) (hl : H₁ t r < H₂ t r) (ht : 17 ≤ t)
    (f : ℕ) (hf : f=t-r) :
    (t%64 ∈ winners f → Beats t r) ∧
    (t%64 ∈ excluded f \ winners f → deltaLat t r < deltaStandard t r) ∧
    (t%64 ∉ excluded f → deltaStandard t r = deltaLat t r ∧
      ∃ T, Standard T ∧ Covers t r T ∧ density T=deltaLat t r) := by
  have hr := h.ht
  have he : r=t-f := by omega
  have hc : t%64 ∈ winners f ↔ Class (C t r) := by
    simp only [winners,mem_filter,mem_range,and_iff_right (show t%64<64 by omega)]
    apply class_periodic
    unfold C;omega
  have hs : t%64 ∉ excluded f ↔ Survives (C t r) := by
    rw [he,difference _ _ (by omega)]
    simp [excluded,show t%64<64 by omega]
  rw [mem_sdiff,hc,hs]
  refine ⟨fun hu => exact_H h.lower h.hr h.ht ?_ ?_,?_,survivor h hl ht⟩
  · rw [max_eq_right hl.le]
    exact win₂ (by have := h.cmin;omega) hu
  · intro hh;have := (Prod.mk.inj hh).1;omega
  · rintro ⟨ha,hb⟩
    exact miss_gap h hl ht hb (mt hs.mpr (not_not.mpr ha))

end Broadcast.Grid.Index
end
