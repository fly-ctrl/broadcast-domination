import Broadcast.FamilyH
import Broadcast.Indices
import Broadcast.ExactF
/-! The two constructions for Theorem H. -/
noncomputable section
namespace Broadcast.Grid.Index
open Plane.Near

def P (t r : ℕ) : Pt := (L t r,0)
def Q (t r : ℕ) : Pt := (M t r-J t r,J t r)
def W (t r : ℕ) : Pt := (2*M t r-2*J t r-J t r/2,J t r/2)

variable {t r : ℕ}

theorem dims (t r : ℕ) : (C t r:ℝ) = 2*M t r+(e t r:ℝ) := by exact_mod_cast recombine t r

theorem map_P (t r : ℕ) : Plane.embed (P t r) = A (C t r) (J t r) (e t r) := by
  ext <;> simp [P,A,L,Plane.embed]
  linarith [dims t r]

theorem map_Q (t r : ℕ) : Plane.embed (Q t r) = B (C t r) (J t r) (e t r) := by
  ext <;> simp [Q,B,Plane.embed]
  linarith [dims t r]

theorem map_W (t r : ℕ) :
    Plane.embed (W t r) = V (C t r) (J t r) (e t r) (J t r%2:ℤ) := by
  have he : (J t r:ℝ) = 2*((J t r/2:ℤ):ℝ) + (J t r%2:ℤ) := by exact_mod_cast
    (show J t r = 2*(J t r/2) + J t r%2 by omega)
  ext <;> simp [W,V,Plane.embed] <;> linarith [dims t r]

theorem Range.split_pair (h : Range t r) : Split (P t r) (Q t r) (W t r) := by
  constructor <;> simp only [Plane.embed,P,Q,W,Int.cast_zero]
  · exact_mod_cast h.Lpos
  · exact_mod_cast (show 0 < J t r/2 by have := h.Jpos; omega)
  · exact_mod_cast (show J t r/2 < J t r by have := h.Jpos; omega)

theorem large_cover (h : Range t r) (hs : Strict t r) (hc : 96 ≤ C t r) :
    Plane.Covers t r (lifted (P t r) (Q t r) (W t r)) := by
  have h₁ : H₁ t r < H₃ t r := (le_max_left ..).trans_lt hs
  have hr : (r:ℝ) = 4*t - (C t r:ℝ) := by exact_mod_cast r_eq t r
  have hh : 13*(C t r:ℝ) < 40*t := by exact_mod_cast h.large_ratio (by omega) (by linarith [h.upper₃])
  have ht : 3*(t:ℝ) ≤ C t r := by exact_mod_cast h.cmin
  have hc' : (96:ℝ) ≤ C t r := by exact_mod_cast hc
  have hj : -9 ≤ 16*(J t r:ℝ)-3*(C t r:ℝ) ∧ 16*(J t r:ℝ)-3*(C t r:ℝ) ≤ 9 := by
    exact_mod_cast (show -9 ≤ 16*J t r-3*C t r ∧ 16*J t r-3*C t r ≤ 9 by
      have := roundJ t r; have := recombine t r; have := even_or_odd t r; omega)
  rw [lifted,map_P,map_Q,map_W,hr]
  exact cover hc' (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith) (by linarith)
    (even_or_odd t r) (by omega)

theorem diagonal_eq (h : t ≠ 6) : (H₃ t t:ℝ) = Diagonal.D t := by
  have hj : J t t = (Diagonal.k t:ℤ)+Diagonal.e t+Diagonal.d t := by
    simp only [J,e,M,C,Diagonal.k,Diagonal.d,Diagonal.e,if_neg h]; omega
  have hl : L t t = 5*(Diagonal.k t:ℤ)-4*Diagonal.d t := by
    rw [L,hj]; simp only [e,M,C,Diagonal.k,Diagonal.e]; omega
  rw [H₃,hj,hl,Diagonal.D]
  push_cast
  ring

set_option maxHeartbeats 2000000 in
theorem early : ∀ t r : Fin 32, 3 ≤ t.val → 2 ≤ r.val → r.val ≤ t.val →
    C t.val r.val < 96 → Strict t.val r.val → t.val = r.val ∧ 5 ≤ t.val := by decide +kernel

theorem two (h : Range t r) (hs : Strict t r) (hn : (t,r) ≠ (6,6)) :
    ∃ p q v, Split p q v ∧ Plane.Covers t r (lifted p q v) ∧
      Covers t r (pair p q v) ∧ density (pair p q v) = 2/(H₃ t r:ℝ) := by
  by_cases hc : 96 ≤ C t r
  · have hp := h.split_pair
    have hv := large_cover h hs hc
    refine ⟨_,_,_,hp,hv,pair_covers hv,?_⟩
    rw [hp.density_eq]; simp [P,Q,H₃,mul_comm]
  · have ht := h.cmin
    have hr := h.ht
    obtain ⟨eq,he⟩ := early ⟨t,by omega⟩ ⟨r,by omega⟩ h.lower h.hr hr (by simpa using lt_of_not_ge hc) hs
    change t=r at eq
    change 5 ≤ t at he
    subst r
    have ht' : 4 ≤ t := by omega
    rw [diagonal_eq (by rintro rfl; exact hn rfl)]
    exact ⟨_,_,_,Diagonal.split_pair ht',Diagonal.plane_cover ht',Diagonal.grid_cover ht',
      Diagonal.density_eq ht'⟩

end Broadcast.Grid.Index
end
