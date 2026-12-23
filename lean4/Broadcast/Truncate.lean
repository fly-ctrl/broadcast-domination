import Broadcast.RimTest
/-! Capping receiver coordinates at eight keeps all possible
interactions with the six by six patch. A linear phase shift absorbs
the removed distances elsewhere, even across the two side boundaries. -/
open Finset
namespace Broadcast.Board.Rim
open Grid

theorem near_bounds (d : Pt) (hd : d ∈ near2) : d.1.natAbs+d.2.natAbs ≤ 2 := by
  simp only [near2,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def adjusted (l b : Bool) (s i j : ℤ) :=
  (s+signed l (i-min i 8)-4*signed b (j-min j 8))%17

theorem collapse (h l b : Bool) (s i j : ℤ) {d : Pt} (hd : d ∈ near2) :
    core h l b s (i+d.1) (j+d.2) =
    core h l b (adjusted l b s i j) (min i 8+d.1) (min j 8+d.2) := by
  have := near_bounds d hd
  have he : (i+d.1 < 0 ∨ j+d.2 < 0) ↔ min i 8+d.1 < 0 ∨ min j 8+d.2 < 0 := by omega
  have hf : (i+d.1 < 6 ∧ j+d.2 < 6) ↔ min i 8+d.1 < 6 ∧ min j 8+d.2 < 6 := by omega
  have hi : (i+d.1 == 0) = (min i 8+d.1 == 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq];omega
  have hj : (j+d.2 == 0) = (min j 8+d.2 == 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq];omega
  unfold core
  simp only [← he,← hf]
  split
  · rfl
  split
  · have hu : min i 8=i := by omega
    have hv : min j 8=j := by omega
    simp [adjusted,hu,hv,signed]
  · have hr : (s+signed l (i+d.1)-4*signed b (j+d.2))%17 =
        (adjusted l b s i j + signed l (min i 8+d.1)-4*signed b (min j 8+d.2))%17 := by
      cases l <;> cases b <;> simp [adjusted,signed] <;> omega
    rw [hr,hi,hj]

theorem valid (h l b : Bool) (h₀ : ∀ u : Fin 17, Check h l b u.val)
    (s i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    3 ≤ ∑ d ∈ near2, if core h l b s (i+d.1) (j+d.2) then power 3 0 d else 0 := by
  let u : Fin 17 := ⟨(adjusted l b s i j).toNat,by unfold adjusted;omega⟩
  let a : Fin 9 := ⟨(min i 8).toNat,by omega⟩
  let c : Fin 9 := ⟨(min j 8).toNat,by omega⟩
  have ht := of_decide_eq_true (h₀ u a c)
  rw [show (u.val:ℤ)=adjusted l b s i j by dsimp [u,adjusted];omega,
    show (a.val:ℤ)=min i 8 by dsimp [a];omega,
    show (c.val:ℤ)=min j 8 by dsimp [c];omega] at ht
  refine ht.trans_eq (sum_congr rfl ?_)
  intro d hd
  rw [collapse h l b s i j hd]

end Broadcast.Board.Rim
