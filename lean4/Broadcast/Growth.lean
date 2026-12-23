import Broadcast.Insertion
/-! Exact cost of inserting a strip in either direction. -/
open Finset
namespace Broadcast.Board.Rim

variable {m n x y : ℕ} {s : ℤ} {h : Bool}

theorem stretch_x (hm : 16 ≤ m) (hn : 16 ≤ n) (hy : y < n) :
    ∑ i ∈ range 17, (tile (m+17) n h s (↑(8+i:ℕ)) y).toNat = extra n y := by
  let b := decide (y<8)
  refine Eq.trans ?_ ((cycle false h b (inward n b y == 0) (s+8-4*y)).trans (edge_fee hn))
  refine sum_congr rfl ?_
  intro i hi
  rw [mem_range] at hi
  have hx : decide ((↑(8+i:ℕ):ℤ)<8) = false := decide_eq_false (by omega)
  have hv : 6 ≤ inward (m+17) false (↑(8+i:ℕ)) := by simp [inward,signed,base];omega
  have he : decide ((y:ℤ)<8)=b := by unfold b; simp
  have hu := (inside n b y ⟨by omega,by omega⟩).1
  rw [tile,hx,he,far_x hv,if_neg (not_lt.mpr hu)]
  simp only [strip,Bool.false_eq_true,if_false,show s+↑(8+i:ℕ)-4*y=s+8-4*y+i by omega]

theorem stretch_y (hm : 16 ≤ m) (hn : 16 ≤ n) (hx : x < m) :
    ∑ j ∈ range 17, (tile m (n+17) h s x (↑(8+j:ℕ))).toNat = extra m x := by
  let l := decide (x<8)
  refine Eq.trans ?_ ((cycle true h l (inward m l x == 0) (s+x-32)).trans (edge_fee hm))
  refine sum_congr rfl ?_
  intro j hj
  rw [mem_range] at hj
  have hy : decide ((↑(8+j:ℕ):ℤ)<8) = false := decide_eq_false (by omega)
  have hv : 6 ≤ inward (n+17) false (↑(8+j:ℕ)) := by simp [inward,signed,base];omega
  have he : decide ((x:ℤ)<8)=l := by unfold l; simp
  have hu := (inside m l x ⟨by omega,by omega⟩).1
  rw [tile,hy,he,far_y hv,if_neg (not_lt.mpr hu)]
  simp only [strip,if_true,show s+x-4*↑(8+j:ℕ)=s+x-32+ -4*j by omega]

theorem widen (hm : 16 ≤ m) (hn : 16 ≤ n) (h : Bool) (s : ℤ) :
    size (m+17) n h s = size m n h s + (3*n+6) := by
  unfold size
  rw [sum_comm,sum_comm (s:=range m)]
  rw [← extra_total hn,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro y hy
  rw [← stretch_x (h:=h) (s:=s) hm hn (mem_range.mp hy)]
  apply insert_sum (by omega : 8 ≤ m)
  · intro i hi;rw [left (by omega : (i:ℤ)<8)]
  · intro i hi _;rw [Nat.cast_add,Nat.cast_ofNat,right (by omega : 8 ≤ (i:ℤ))]

theorem heighten (hm : 16 ≤ m) (hn : 16 ≤ n) (h : Bool) (s : ℤ) :
    size m (n+17) h s = size m n h s + (3*m+6) := by
  unfold size
  rw [← extra_total hm,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x hx
  rw [← stretch_y (h:=h) (s:=s) hm hn (mem_range.mp hx)]
  apply insert_sum (by omega : 8 ≤ n)
  · intro j hj;rw [bottom (by omega : (j:ℤ)<8)]
  · intro j hj _;rw [Nat.cast_add,Nat.cast_ofNat,top (by omega : 8 ≤ (j:ℤ))]

end Broadcast.Board.Rim
