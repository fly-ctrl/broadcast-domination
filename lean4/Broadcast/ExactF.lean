import Broadcast.DiagonalPair
import Broadcast.ExactE
/-! Theorem F, including both strict comparisons and failure to be a
single translated lattice even though the plane lattice value is met. -/
open scoped ENNReal
noncomputable section
namespace Broadcast.Grid.Diagonal
variable {t : ℕ}

theorem estimate : (F t:ℝ) ≤ (k t:ℝ)^2 := by
  exact_mod_cast (show F t ≤ (k t)^2 by simp only [F,k]; split <;> omega)

theorem difference (t : ℕ) :
    D t - ((t:ℝ)^2+(k t:ℝ)^2) =
    d t*((k t:ℝ)-4*d t)-4*d t*(e t:ℝ)+(k t:ℝ)*e t-(e t:ℝ)^2 := by
  have he : (t:ℝ) = 2*k t+(e t:ℝ) := by exact_mod_cast
    (show t = 2*k t+e t by unfold k e; omega)
  unfold D
  linear_combination -(t+2*(k t:ℝ)+e t)*he

theorem odd_improvement (ht : 5 ≤ t) (ho : t%2=1) :
    (t:ℝ)^2+(F t:ℝ) < D t := by
  have he : e t = 1 := ho
  have h₁ : 0 ≤ (k t:ℝ)-4*d t := sub_nonneg.mpr (by exact_mod_cast
    (show 4*d t ≤ k t by simp only [d,k,e,ho]; split <;> omega))
  have h₂ : 4*(d t:ℝ)+1 < k t := by exact_mod_cast
    (show 4*d t+1 < k t by simp only [d,k,e,ho]; split <;> omega)
  have hh := difference t
  rw [he,Nat.cast_one] at hh
  linarith only [hh,h₂,estimate (t:=t),mul_nonneg (by positivity : (0:ℝ) ≤ d t) h₁]

theorem even_improvement (ht : 10 ≤ t) (ho : t%2=0) :
    (t:ℝ)^2+(F t:ℝ) < D t := by
  have he : e t = 0 := ho
  have h₁ : 0 < (k t:ℝ)-4*d t := sub_pos.mpr (by exact_mod_cast
    (show 4*d t < k t by simp only [d,k,e,ho]; split <;> omega))
  have h₂ : (0:ℝ) < d t := by exact_mod_cast
    (show 0 < d t by simp only [d,k,e,ho]; split <;> omega)
  have hh := difference t
  rw [he,Nat.cast_zero] at hh
  linarith only [hh,estimate (t:=t),mul_pos h₂ h₁]

theorem improvement (hh : (5 ≤ t ∧ t%2=1) ∨ (10 ≤ t ∧ t%2=0)) :
    density (towers t) < 2 / ((t:ℝ)^2+F t) := by
  have ht : 4 ≤ t := by omega
  rw [density_eq ht]
  have h₀ : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  exact hh.elim (fun ⟨h,g⟩ => odd_improvement h g) (fun ⟨h,g⟩ => even_improvement h g)

theorem multiple (ht : 4 ≤ t) (hd : 16 ∣ t) :
    ¬Single (towers t) ∧ ¬Plane.Single (plane t) ∧
    Plane.density (plane t) = Plane.deltaLat t t ∧
    density (towers t) = 128/(81*(t:ℝ)^2) := by
  have hx : 2*(W t).2 < (Q t).2 := by simp only [W,Q,d,k,e]; split <;> omega
  obtain ⟨h₁,h₂⟩ := (split_pair ht).not_single hx
  have hu : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have he : D t = 81*(t:ℝ)^2/64 := by
    have h₁ : 2*(k t:ℝ)=t := by exact_mod_cast (show 2*k t=t by unfold k; omega)
    have h₂ : 16*(d t:ℝ)=t := by exact_mod_cast
      (show 16*d t=t by simp only [d,k,e]; split <;> omega)
    have h₃ : e t = 0 := by unfold e; omega
    have hk : (k t:ℝ)=t/2 := by linarith
    have hd' : (d t:ℝ)=t/16 := by linarith
    rw [D,h₃,Nat.cast_zero,hk,hd']; ring
  refine ⟨h₁,h₂,?_,?_⟩
  · rw [plane_density ht,he,Plane.exact_E hu le_rfl,
      max_eq_right (by nlinarith [sq_pos_of_pos hu] :
        (2*(t:ℝ)-t)^2+(t:ℝ)^2/4 ≤ 9*(4*(t:ℝ)-t)^2/64)]
    congr 2
    ring
  · rw [density_eq ht,he]; field_simp; norm_num

end Broadcast.Grid.Diagonal
namespace Broadcast.Grid
open Diagonal

theorem exact_F {t : ℕ} (ht : 4 ≤ t) :
    Covers t t (towers t) ∧ Plane.Covers t t (plane t) ∧
    density (towers t) = 2/D t ∧ delta t t ≤ 2/D t ∧
    (((5 ≤ t ∧ t%2=1) ∨ (10 ≤ t ∧ t%2=0)) → density (towers t) < 2/((t:ℝ)^2+F t)) ∧
    (16 ∣ t → ¬Single (towers t) ∧ ¬Plane.Single (plane t) ∧
      Plane.density (plane t) = Plane.deltaLat t t ∧
      density (towers t) = 128/(81*(t:ℝ)^2)) :=
  ⟨grid_cover ht,plane_cover ht,density_eq ht,upper ht,improvement,multiple ht⟩

end Broadcast.Grid
end
