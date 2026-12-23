import Broadcast.Pick
/-! When the outside alone cannot fill a deficit there must be a
further contributing tower. If there is no such deficit the placement
must itself be checked, and extensions still have to be considered. -/
namespace Broadcast.Quarter
open Packed Finset

def diff (r : ℕ) := 31*ones+r-outer

theorem lane_diff {r : ℕ} (hr : Residual r) (i : ℕ) :
    lane (diff r) i = if i∈inner then 31+lane r i-lane outer i else 0 := by
  have hh (j : ℕ) : lane (31*ones) j + lane r j < 2048 := by
    rw [small_ones (by decide : 31<2048)]
    have := hr.le j;split <;> omega
  have hf (j : ℕ) : lane outer j ≤ lane (31*ones+r) j := by
    rw [lane_add hh,small_ones (by decide : 31<2048)]
    split
    · have := outer_le j;omega
    · simp [lane_outer,lane_col7,lane_row7,‹j∉inner›]
  rw [diff,lane_sub hf,lane_add hh,small_ones (by decide : 31<2048)]
  split
  · rfl
  · simp [hr.zero ‹_›]

theorem lane_open {r : ℕ} (hr : Residual r) (i : ℕ) :
    lane (openBits r) i = if lane outer i < lane r i then 1 else 0 := by
  change lane (((diff r) >>> 5) &&& ones) i = _
  rw [lane_trim (by decide : 5≤11) (by intro j;rw [lane_ones];split <;> decide),
    lane_diff hr,lane_ones]
  by_cases hi : i∈inner
  · rw [if_pos hi,if_pos hi,Nat.shiftRight_eq_div_pow,
      show (1:ℕ)=2^1-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
    have := outer_le i
    have := hr.le i
    norm_num
    split <;> omega
  · simp [hi,hr.zero hi]

theorem open_sub (r : ℕ) : openBits r ≼ₘ board := (below_right _ _).trans ones_sub

theorem no_way_ok {r u : ℕ} (hr : Residual r) (hu : u ≼ₘ board)
    (hf : ∀ i∈inner, lane r i ≤ lane outer i + lane (signal u) i) :
    noWay r u = false := by
  have le (j : ℕ) : lane (signal u) j ≤ lane (diff r) j := by
    rw [lane_signal hu,lane_diff hr]
    split
    · have := amount_le hu ‹_›
      have := outer_le j;omega
    · exact le_rfl
  have hm : (diff r - signal u) &&& (32*ones) = 0 := by
    apply lane_ext
    intro i
    rw [lane_and,lane_sub le,lane_diff hr,small_ones (by decide : 32<2048),lane_zero]
    by_cases hi : i∈inner
    · rw [if_pos hi,if_pos hi]
      have hs := hf i hi
      have hl : 31+lane r i-lane outer i - lane (signal u) i < 32 := by omega
      have aux : ∀ k : Fin 32, k.val &&& 32=0 := by decide +kernel
      exact aux ⟨_,hl⟩
    · simp [hi]
  change (!(Nat.beq ((diff r - signal u) &&& (32*ones)) 0))=false
  rw [hm];rfl

theorem choices_sub (u d : ℕ) : choices u d ≼ₘ u := by
  rw [choices]
  cases Nat.beq d 0
  · exact below_left _ _
  · exact .refl _

def Hit (t p : ℕ) := ∃ i, t.testBit i = true ∧ p.testBit i = true

theorem choices_hit {a u h t x y : ℕ} (l : Live t a u h) (v : Violation t x y)
    (ne : a≠t) : Hit t (choices u (openBits (lack a))) := by
  have ha := l.inside.trans v.ok.1
  let S := cells t \ cells a
  have he (i : ℕ) : amountAt a i + ∑ j∈S, sig i j = amountAt t i := by
    rw [add_comm];exact sum_sdiff (cells_mono l.inside v.ok.1)
  have hx (j : ℕ) (hj : j∈S) : t.testBit (11*j)=true ∧ u.testBit (11*j)=true := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hj
    have ht := (cell_test v.ok.1).mp h₁
    refine ⟨ht,?_⟩
    have hv := l.cover _ ht
    rw [Nat.testBit_or,Bool.or_eq_true] at hv
    exact hv.resolve_left fun hh => h₂ ((cell_test ha).mpr hh)
  by_cases ho : openBits (lack a)=0
  · have hu : S.Nonempty := by
      by_contra hn
      have hb : cells t ⊆ cells a := by
        intro j hj;by_contra hne;exact hn ⟨j,mem_sdiff.mpr ⟨hj,hne⟩⟩
      have eq := Subset.antisymm (cells_mono l.inside v.ok.1) hb
      exact ne ((encode_cells ha).symm.trans ((congrArg selectCells eq).trans (encode_cells v.ok.1)))
    obtain ⟨j,hj⟩ := hu
    rw [ho,show choices u 0=u by rfl]
    exact ⟨_,hx j hj⟩
  obtain ⟨i,hi,hl⟩ := lowest_cell (open_sub _) ho
  have hlo := (mem_filter.mp hi).2
  rw [lane_open (lack_ok ha)] at hlo
  have hr : lane outer i < lane (lack a) i := by split at hlo <;> omega
  have hinner : i∈inner := by
    by_contra hub
    rw [(lack_ok ha).zero hub] at hr;omega
  rw [lane_lack ha,if_pos hinner,remAt,lane_outer] at hr
  have hg := v.ok.2.2.2 i hinner
  have hx₁ := (lane_below v.ok.2.1 i).le
  have hy₁ := (lane_below v.ok.2.2.1 i).le
  have hsup : ∃ j∈S, 1 ≤ sig i j := by
    by_contra! hnil
    have heq : ∑ j∈S, sig i j = 0 :=
      sum_eq_zero fun j hj => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hnil j hj))
    have := he i;omega
  obtain ⟨j,hj,hp⟩ := hsup
  obtain ⟨ht,hu⟩ := hx _ hj
  refine ⟨_,ht,?_⟩
  have hb : Nat.beq (openBits (lack a)) 0=false := by
    apply Bool.eq_false_iff.mpr
    intro heq;rw [Nat.beq_eq] at heq;exact ho heq
  rw [choices,hb,Bool.cond_false,hl]
  change (u &&& ((atom i * reach2) >>> (11*24))).testBit (11*j)=true
  rw [Nat.testBit_and,hu,bit_at,lane_shift,
    (stencil j (cells_sub t (mem_sdiff.mp hj).1) i hinner).1,if_pos hp]
  decide

end Broadcast.Quarter
