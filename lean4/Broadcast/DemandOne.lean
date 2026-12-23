import Broadcast.Short
import Mathlib.Tactic.LinearCombination
/-! The known demand-one formula used in the comparison in §4.
Inject a full taxicab ball into the residues of a cyclic pattern. -/
open Finset
noncomputable section
namespace Broadcast.Grid
namespace One
def index (m : ℕ) := 2*m*(m+1)+1
def slope (m : ℕ) := 2*(m:ℤ)+1

theorem positive (m : ℕ) : 0 < index m := by unfold index;omega

theorem tiny {m : ℕ} {x y a b : ℤ} (hx : |x|+|y| ≤ 2*(m:ℤ))
    (ha : |a|≤m+1) (hb : |b|≤m+1) (hd : (index m:ℤ) ∣ a*x+b*y) :
    a*x+b*y=0 := by
  have he : |a*x+b*y|<(index m:ℤ) := by
    calc
      _ ≤ |a*x|+|b*y| := abs_add_le _ _
      _ ≤ ((m:ℤ)+1)*|x| + (m+1)*|y| := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
      _ = (m+1)*(|x|+|y|) := by ring
      _ ≤ (m+1)*(2*(m:ℤ)) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ < _ := by unfold index;push_cast;linarith
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [abs_eq_max_neg] at he; omega)

theorem clear {m : ℕ} {x y : ℤ} (hx : |x|+|y| ≤ 2*(m:ℤ))
    (hd : (index m:ℤ) ∣ x-slope m*y) : x=0 ∧ y=0 := by
  have h₁ : (m:ℤ)*x+(m+1)*y=0 := by
    apply tiny hx (by simp) (by rw [abs_of_nonneg (by positivity)])
    rw [show (m:ℤ)*x+(m+1)*y=m*(x-slope m*y)+index m*y by unfold slope index;push_cast;ring]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_right ..)
  have h₂ : ((m:ℤ)+1)*x+(-m:ℤ)*y=0 := by
    apply tiny hx (by rw [abs_of_nonneg (by positivity)]) (by simp)
    rw [show ((m:ℤ)+1)*x+(-m:ℤ)*y=(m+1)*(x-slope m*y)+index m*y by unfold slope index;push_cast;ring]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_right ..)
  have hp : (index m:ℤ)≠0 := by exact_mod_cast (positive m).ne'
  constructor
  · apply (mul_eq_zero.mp (show (index m:ℤ)*x=0 from ?_)).resolve_left hp
    unfold index;push_cast;linear_combination (m:ℤ)*h₁+((m:ℤ)+1)*h₂
  · apply (mul_eq_zero.mp (show (index m:ℤ)*y=0 from ?_)).resolve_left hp
    unfold index;push_cast;linear_combination ((m:ℤ)+1)*h₁-(m:ℤ)*h₂

theorem all_phases (m : ℕ) :
    (diamond 0 m).image (res (index m) (slope m))=Ico 0 (index m:ℤ) := by
  have hi : Set.InjOn (res (index m) (slope m)) (diamond 0 m) := by
    intro p hp q hq he
    have hm : |p.1-q.1| + |p.2-q.2| ≤ 2*(m:ℤ) := by
      simp [dist] at hp hq; simp only [abs_eq_max_neg];omega
    have hd : (index m:ℤ) ∣ p.1-q.1-slope m*(p.2-q.2) := by
      rw [show p.1-q.1-slope m*(p.2-q.2)=p.1-slope m*p.2-(q.1-slope m*q.2) by ring,
        Int.dvd_iff_emod_eq_zero,←Int.emod_eq_emod_iff_emod_sub_eq_zero]
      exact he
    obtain ⟨h₁,h₂⟩ := clear hm hd
    exact Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂)
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨p,_,rfl⟩ := mem_image.mp hz
    have h : (0:ℤ) < index m := by exact_mod_cast positive m
    exact mem_Ico.mpr ⟨Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h⟩
  rw [card_image_of_injOn hi,diamond_card,Int.card_Ico]
  unfold index;omega

theorem construction (m : ℕ) :
    Covers (m+1) 1 (cyclic (index m) (slope m) {0}) ∧
    density (cyclic (index m) (slope m) {0}) = 1/(index m:ℝ) := by
  have hn := positive m
  refine ⟨cyclic_covers hn _ _ _ _ (diamond 0 m) ?_,?_⟩
  · intro i
    have hv : -(i.val:ℤ) % (index m:ℤ) ∈ Ico 0 (index m:ℤ) :=
      mem_Ico.mpr ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
    rw [←all_phases] at hv
    obtain ⟨p,hp,he⟩ := mem_image.mp hv
    have hm : ((i.val:ℤ) + (p.1-slope m*p.2)) % (index m:ℤ) = 0 := by
      rw [← Int.add_emod_emod,show (p.1-slope m*p.2)%(index m:ℤ) = _ from he,Int.add_emod_emod]
      simp
    refine le_trans ?_ (single_le_sum (f:=fun q : Pt =>
      if ((i.val:ℤ)+(q.1-slope m*q.2))%(index m:ℤ)∈({0}:Finset ℤ)
      then power (m+1) 0 q else 0) (by intros;omega) hp)
    simp [hm,power,dist] at *;omega
  · rw [cyclic_density hn _ (by simp [hn]),card_singleton,Nat.cast_one]

end One
theorem exact_one (m : ℕ) :
    delta (m+1) 1=1/(2*(m:ℝ)*(m+1)+1) := by
  apply le_antisymm
  · obtain ⟨hc,hd⟩ := One.construction m
    refine (delta_le hc).trans_eq ?_;rw [hd,One.index];push_cast;rfl
  · have hh := capped_lower (by decide : 0<1) (show 1≤m+1 by omega)
    rw [show 2/((2*((m+1:ℕ):ℝ)-(1:ℕ))^2+(((1:ℕ):ℝ)^2+2)/3) =
      1/(2*(m:ℝ)*(m+1)+1) by push_cast;field_simp;ring] at hh
    exact hh

end Broadcast.Grid
end
