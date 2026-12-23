import Broadcast.RimCover
/-! Lengthening a side by 17. Everything to the far side of the
insertion is shifted together with its corner data. -/
open Finset
namespace Broadcast.Board.Rim

theorem insert_sum {m : ℕ} (hm : 8 ≤ m) (f g : ℕ → ℕ)
    (h₀ : ∀ i < 8, g i=f i) (h₁ : ∀ i, 8 ≤ i → i < m → g (i+17)=f i) :
    ∑ i ∈ range (m+17), g i = ∑ i ∈ range m, f i + ∑ i ∈ range 17, g (8+i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 8+r+17=8+(17+r) by omega,sum_range_add,sum_range_add,sum_range_add]
  have ha : ∑ i ∈ range 8, g i = ∑ i ∈ range 8, f i :=
    sum_congr rfl fun i hi => h₀ i (mem_range.mp hi)
  have hb : ∑ i ∈ range r, g (8+(17+i)) = ∑ i ∈ range r, f (8+i) := by
    refine sum_congr rfl ?_
    intro i hi
    rw [mem_range] at hi
    rw [show 8+(17+i)=8+i+17 by omega]
    exact h₁ _ (by omega) (by omega)
  rw [ha,hb]
  omega

theorem core_same {h l b : Bool} {s t i j : ℤ} (he : s%17=t%17) :
    core h l b s i j = core h l b t i j := by
  have hh : (s+signed l i-4*signed b j)%17=(t+signed l i-4*signed b j)%17 := by omega
  simp only [core,he,hh]

variable {x y s : ℤ} {m n : ℕ} {h : Bool}
theorem left (hx : x<8) : tile (m+17) n h s x y = tile m n h s x y := by
  simp [tile,patch,phase,inward,base,hx]
theorem bottom (hy : y<8) : tile m (n+17) h s x y = tile m n h s x y := by
  simp [tile,patch,phase,inward,base,hy]

theorem right (hx : 8 ≤ x) : tile (m+17) n h s (x+17) y = tile m n h s x y := by
  have hv : inward (m+17) false (x+17)=inward m false x := by
    simp [inward,signed,base];omega
  simp only [tile,decide_eq_false (show ¬x+17<8 by omega),
    decide_eq_false (show ¬x<8 by omega),patch,hv]
  apply core_same
  simp only [phase,base,Bool.false_eq_true,if_false]
  omega

theorem top (hy : 8 ≤ y) : tile m (n+17) h s x (y+17) = tile m n h s x y := by
  have hv : inward (n+17) false (y+17)=inward n false y := by
    simp [inward,signed,base];omega
  simp only [tile,decide_eq_false (show ¬y+17<8 by omega),
    decide_eq_false (show ¬y<8 by omega),patch,hv]
  apply core_same
  simp only [phase,base,Bool.false_eq_true,if_false]
  omega

def strip (v h b e : Bool) (s : ℤ) (k : ℕ) :=
  let r := (s + if v then -4*(k:ℤ) else (k:ℤ))%17
  (bulk r || (e && side (if v then vert h b else hor h b) r)).toNat

set_option maxHeartbeats 2500000 in
theorem cycle_check : ∀ (v h b e : Bool) (s : Fin 17),
    (∑ i ∈ range 17, strip v h b e s.val i) = 3 + if e then 3 else 0 := by decide +kernel

theorem cycle (v h b e : Bool) (s : ℤ) :
    (∑ i ∈ range 17, strip v h b e s i) = 3 + if e then 3 else 0 := by
  let t : Fin 17 := ⟨(s%17).toNat,by omega⟩
  refine Eq.trans ?_ (cycle_check v h b e t)
  apply sum_congr rfl
  intro i _
  simp only [strip,show (t.val:ℤ)=s%17 by dsimp [t];omega,Int.emod_add_emod]

def extra (n x : ℕ) :=
  3 + (if x=0 then 3 else 0) + (if x=n-1 then 3 else 0)

theorem edge_fee {x n : ℕ} (hn : 16 ≤ n) :
    3 + (if inward n (decide (x<8)) x == 0 then 3 else 0) = extra n x := by
  simp [extra,inward,base,signed]
  split_ifs <;> omega

theorem extra_total {n : ℕ} (hn : 16 ≤ n) :
    ∑ i ∈ range n, extra n i = 3*n + 6 := by
  simp only [extra,sum_add_distrib,sum_const,card_range,smul_eq_mul]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega : 0<n))
      (f:=fun x => if x=0 then 3 else 0) (by intro x _ hx; simp [hx]),
      sum_eq_single_of_mem (n-1) (mem_range.mpr (by omega : n-1<n))
      (f:=fun x => if x=n-1 then 3 else 0) (by intro x _ hx; simp [hx])]
  simp;omega

end Broadcast.Board.Rim
