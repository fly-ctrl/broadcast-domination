import Broadcast.SecondRows
/-! Soundness of both recursion layers, for arbitrary traversal depths.
Either exhausted depth is rejected unless the candidate list was empty.
Hence a successful root check suffices without a search-size assumption. -/
namespace Broadcast.Quarter
open Packed Finset

variable {t x y a u h p : ℕ}

theorem no_open (hv : Admissible t x y) : openBits (lack t)=0 := by
  apply lane_ext
  intro i
  rw [lane_open (lack_ok hv.1),lane_zero]
  apply if_neg
  by_cases hi : i∈inner
  · have hx := (lane_below hv.2.1 i).le
    have hy := (lane_below hv.2.2.1 i).le
    have hh := hv.2.2.2 i hi
    rw [lane_outer,lane_lack hv.1,if_pos hi,remAt]
    omega
  · rw [(lack_ok hv.1).zero hi];omega

theorem Hit.ne (hh : Hit t p) : p≠0 := by
  intro hp
  obtain ⟨_,_,h⟩ := hh
  simp [hp] at h

theorem sub_sound {go : Job}
    (ig : ∀ a u h, Live t a u h → go a u h=true → False)
    (n : ℕ) (ls : Live t a u h) (hp : p ≼ₘ u) (hit : Hit t p)
    (hc : subcases go a n u h p = true) : False := by
  induction n generalizing u h p with
  | zero =>
    rw [subcases,Nat.beq_eq] at hc
    exact hit.ne hc
  | succ n ih =>
    have hn : Nat.beq p 0=false := Bool.eq_false_iff.mpr fun hh => hit.ne (Nat.beq_eq.mp hh)
    obtain ⟨j,hj,he⟩ := lowest_cell (hp.trans ls.free) hit.ne
    have hu := cells_mono hp ls.free hj
    rw [subcases,hn,Bool.cond_false] at hc
    dsimp only at hc
    rw [he,Bool.and_eq_true] at hc
    cases ht : t.testBit (11*j)
    · refine ih (p:=p ^^^ atom j) (ls.pass hu ht) ?_ ?_ hc.2
      · rw [atom_bit]
        intro i hi
        by_cases he : 11*j=i
        · subst i
          rw [cut_apart ((cell_test (hp.trans ls.free)).mp hj)] at hi
          contradiction
        · rw [cut_mem he] at hi ⊢
          exact hp i hi
      · obtain ⟨i,hi,hp'⟩ := hit
        have hn : 11*j≠i := by rintro rfl;simp [ht] at hi
        exact ⟨i,hi,by rw [atom_bit,cut_mem hn];exact hp'⟩
    · exact ig _ _ _ (ls.take hu ht) hc.1

theorem dfs_sound (v : Violation t x y) (n : ℕ) (ls : Live t a u h)
    (hc : dfsAt n a u h=true) : False := by
  induction n generalizing a u h with
  | zero => simp [dfsAt] at hc
  | succ n ih =>
    have ha := ls.inside.trans v.ok.1
    have hs := v.exp ls ls.inside
    have hn : prune a (lack a) h=false := by
      change Nat.ble (limit a h+1) (spent a)=false
      rw [Bool.eq_false_iff]
      intro hi; rw [Nat.ble_eq] at hi
      omega
    have lv := v.filter_live ls
    have hw := no_way_ok (lack_ok ha) lv.free (residual_join v.ok lv.cover ha lv.free)
    rw [dfsAt] at hc
    change (bif prune a (lack a) h then true else
      bif noWay (lack a) (reduce a u h (lack a)) then true else
        (!(Nat.beq (openBits (lack a)) 0) || completeAt a (lack a)) &&
        subcases (dfsAt n) a 81 (reduce a u h (lack a)) h
          (choices (reduce a u h (lack a)) (openBits (lack a)))) = true at hc
    rw [hn,Bool.cond_false,hw,Bool.cond_false,Bool.and_eq_true] at hc
    by_cases he : a=t
    · subst a
      have hh := hc.1
      rw [no_open v.ok] at hh
      rw [show Nat.beq 0 0=true by rfl, Bool.not_true, Bool.false_or] at hh
      exact complete_ok v hh
    · exact sub_sound (go:=dfsAt n) (fun _ _ _ l hf => ih l hf) 81 lv (choices_sub _ _)
        (choices_hit lv v he) hc.2

theorem local_bill (hv : Admissible t x y) (hc : dfsAt 82 0 board allKeys=true) :
    7905 + charged t x ≤ 32*(score t + count x + count y) + earned t y := by
  by_contra! h
  exact dfs_sound (Violation.mk hv h) 82 (Live.start hv.1) hc

end Broadcast.Quarter
