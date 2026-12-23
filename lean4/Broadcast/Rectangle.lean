import Broadcast.Probes
/-! Directed rounding in the two inverse coordinates reduces a grid
construction to a rectangle. No division by a rounded determinant. -/
open Finset
namespace Broadcast.Grid.Index

variable {p q z w : ℤ} {t r : ℕ}

theorem round_half (x : ℤ) {m : ℤ} (hm : 0 < m) :
    ∃ i : ℤ, |2*(x-i*m)| ≤ m := by
  let n := (x+m/2)/m
  have h₁ := Int.emod_nonneg (x+m/2) hm.ne'
  have h₂ := Int.emod_lt_of_pos (x+m/2) hm
  have h₃ : (x+m/2)%m+n*m = x+m/2 := by
    rw [mul_comm n]; exact Int.emod_add_mul_ediv ..
  refine ⟨n,?_⟩
  rw [abs_le]; omega

theorem centered (h : Normal p q z w) (x y : ℤ) :
    ∃ i j : ℤ, |2*(x-(i*p-j*z))| ≤ p+z ∧ |2*(y-(i*q+j*w))| ≤ q+w := by
  obtain ⟨i,hi⟩ := round_half (x*w+y*z) h.pos
  obtain ⟨j,hj⟩ := round_half (y*p-x*q) h.pos
  have hw := h.hp.le.trans h.hw
  have aux (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (u v c : ℤ) (hu : |u| ≤ H p q z w) (hv : |v| ≤ H p q z w)
      (he : c*H p q z w = a*u+b*v) : |c| ≤ a+b := by
    apply le_of_mul_le_mul_right _ h.pos
    rw [← abs_of_pos h.pos,← abs_mul,he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_pos h.pos,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
  refine ⟨i,j,aux p z h.hp.le h.hz _ _ _ hi (show |-(2*(y*p-x*q-j*H p q z w))| ≤ H p q z w by rwa [abs_neg])
    (by unfold H; ring),aux q w h.hq hw _ _ _ hi hj (by unfold H; ring)⟩

def near9 : List Pt := [(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,1),(1,-1),(-1,-1)]

def segment (n : ℤ) := (List.range (2*(n/2).toNat+1)).map fun a : ℕ => (a:ℤ)-n/2

theorem in_segment {x n : ℤ} (h : |2*x| ≤ n) : x ∈ segment n := by
  rw [abs_le] at h
  rw [segment,List.mem_map]
  refine ⟨(x+n/2).toNat,?_,?_⟩
  · rw [List.mem_range]; omega
  · omega

def rec9 (t r : ℕ) (p q z w : ℤ) : Bool :=
  (segment (p+z)).all fun x => (segment (q+w)).all fun y =>
    decide (x%2=y%2 → (r:ℤ) ≤ (near9.map (light t p q z w x y)).sum)

theorem verify9 (h : Normal p q z w) (hc : rec9 t r p q z w = true) :
    Covers t r (form p q z w) := by
  apply (served h.toParity h.pos).mpr
  intro x y hxy
  obtain ⟨i,j,hi,hj⟩ := centered h x y
  simp only [rec9,List.all_eq_true,decide_eq_true_eq] at hc
  let v := (i,j)
  have hv := valid_twist (step p q z w v)
  rw [map_step h.toParity] at hv
  change (i*p-j*z)%2=(i*q+j*w)%2 at hv
  have he := hc _ (in_segment hi) _ (in_segment hj) (by omega)
  refine ⟨near9.toFinset.image (fun a => v+a),?_⟩
  rw [sum_image (by intro _ _ _ _ hab; exact add_left_cancel hab),List.sum_toFinset _
    (by decide : near9.Nodup)]
  apply he.trans_eq
  congr 1
  apply List.map_congr_left
  intro a _
  dsimp [light,v]
  simp only [beam]
  rw [show x - ((i+a.1)*p-(j+a.2)*z) = x-(i*p-j*z)-(a.1*p-a.2*z) by ring,
      show y - ((i+a.1)*q+(j+a.2)*w) = y-(i*q+j*w)-(a.1*q+a.2*w) by ring]

end Broadcast.Grid.Index
