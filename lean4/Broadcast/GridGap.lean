import Broadcast.Tiling
import Broadcast.Short

/-! The parity correction in §§3–4. The constructed lattice covers even
real receivers. Restricting it to the grid changes neither towers nor density. -/
noncomputable section
namespace Broadcast.Plane

theorem integral_lattice {A B : Pt} (hA : A ∈ Set.range embed) (hB : B ∈ Set.range embed) :
    Integral (lattice A B) := by
  rintro p hp
  obtain ⟨i,j,rfl⟩ := mem_lattice.mp hp
  obtain ⟨u,rfl⟩ := hA
  obtain ⟨v,rfl⟩ := hB
  exact ⟨(u.1*i+v.1*j,u.2*i+v.2*j),by simp [embed]⟩

theorem integer_xy {u v : ℤ} (h : u%2 = v%2) :
    xy (u,v) ∈ Set.range embed := by
  refine ⟨((u+v)/2,(u-v)/2),?_⟩
  have h₁ : ((u+v)/2)*2 = u+v := by omega
  have h₂ : ((u-v)/2)*2 = u-v := by omega
  rw [xy_apply]
  apply Prod.ext <;> dsimp [embed] <;> rw [eq_div_iff (by norm_num)]
  · exact_mod_cast h₁
  · exact_mod_cast h₂

theorem gap_integral {D a b : ℕ} (ha : a%2 = D%2) (hb : b%2 = D%2) :
    Integral (Gap.pattern D a b) := by
  apply integral_lattice
  · simpa using integer_xy (u := D) (v := b) (by omega)
  · simpa using integer_xy (u := -(a:ℤ)) (v := D) (by omega)

end Broadcast.Plane

namespace Broadcast.Grid

open Plane.Gap

/-- H₁ uses the greatest admissible product of the two gap widths. -/
def F (r : ℕ) :=
  let m := r/2
  if m%2 = r%2 then m^2 else m^2-1

theorem F_widths {r : ℕ} (hr : 2 ≤ r) :
    ∃ a b : ℕ, a+b ≤ r ∧ a%2 = r%2 ∧ b%2 = r%2 ∧ a*b = F r := by
  unfold F
  dsimp
  split
  · exact ⟨r/2,r/2,by omega,by omega,by omega,by ring⟩
  · refine ⟨r/2-1,r/2+1,by omega,by omega,by omega,?_⟩
    generalize hm : r/2 = m
    cases m
    · omega
    · rw [Nat.succ_sub_one]
      exact Nat.eq_sub_of_add_eq (by ring)

theorem product_bound {r a b : ℕ} (hab : a+b ≤ r) (ha : a%2 = r%2) (hb : b%2 = r%2) :
    a*b ≤ F r := by
  let m := r/2
  have hs : a+b ≤ 2*m := by unfold m; omega
  have hp : a*b ≤ m^2 := by
    nlinarith [Nat.mul_self_le_mul_self hs, sq_nonneg ((a:ℤ)-b)]
  change a*b ≤ if m%2 = r%2 then m^2 else m^2-1
  split
  · exact hp
  next h =>
    by_cases he : a*b = m^2
    · have he' : a+b = 2*m := by
        by_contra h'
        have hl := Nat.mul_self_lt_mul_self (lt_of_le_of_ne hs h')
        nlinarith [sq_nonneg ((a:ℤ)-b)]
      have : a = m := by nlinarith
      omega
    · omega

theorem F_step {r : ℕ} (hr : 2 ≤ r) :
    F (r+2) = F r + 2*(r/2) ∨ F (r+2) = F r + 2*(r/2) + 2 := by
  unfold F
  dsimp
  rw [show (r+2)/2 = r/2+1 by omega]
  have h : 1 ≤ (r/2)^2 := by
    have h' : 1 ≤ r/2 := by omega
    nlinarith
  split <;> split <;> first | omega | (ring_nf; omega)

theorem F_strict {r : ℕ} (hr : 2 ≤ r) : F r < F (r+2) := by
  rcases F_step hr with h|h <;> omega

theorem construct {t r a b : ℕ} (hr : 0 < r) (ht : r ≤ t)
    (hab : a+b ≤ r) (ha : a%2 = r%2) (hb : b%2 = r%2) :
    Covers t r (Plane.pull (pattern (2*t-r:ℕ) a b)) ∧
    density (Plane.pull (pattern (2*t-r:ℕ) a b)) =
      2 / ((2*(t:ℝ)-r)^2 + a*b) := by
  have hI := Plane.gap_integral (D := 2*t-r) (a := a) (b := b) (by omega) (by omega)
  have hD : ((2*t-r:ℕ):ℝ) = 2*(t:ℝ)-r := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have h : Good t r (2*t-r:ℕ) a b :=
    ⟨hD,by positivity,by exact_mod_cast ht,by positivity,by positivity,by exact_mod_cast hab⟩
  refine ⟨Plane.covers_pull hI (covers h),?_⟩
  rw [pattern, Plane.lattice_pull_density (det_ne h) hI, reciprocal h,hD]

theorem grid_A {t r : ℕ} (hr : 2 ≤ r) (ht : r ≤ t) :
    delta t r ≤ 2 / ((2*(t:ℝ)-r)^2 + F r) := by
  obtain ⟨a,b,hab,ha,hb,hf⟩ := F_widths hr
  obtain ⟨hc,he⟩ := construct (by omega : 0 < r) ht hab ha hb
  rw [← hf, Nat.cast_mul]
  exact (delta_le hc).trans_eq he

theorem upper_three {t : ℕ} (ht : 4 ≤ t) :
    delta t 3 ≤ 1 / (2*(t:ℝ)^2-6*t+5) := by
  refine (grid_A (by decide : 2 ≤ 3) (by omega : 3 ≤ t)).trans_eq ?_
  rw [show F 3 = 1 by decide]
  push_cast
  rw [show 2*(t:ℝ)^2-6*t+5 = ((2*(t:ℝ)-3)^2+1)/2 by ring, div_div_eq_mul_div, one_mul]

theorem upper_four {t : ℕ} (ht : 4 ≤ t) :
    delta t 4 ≤ 1 / (2*((t:ℝ)-2)^2+2) := by
  refine (grid_A (by decide : 2 ≤ 4) ht).trans_eq ?_
  rw [show F 4 = 4 by decide]
  push_cast
  rw [show 2*((t:ℝ)-2)^2+2 = ((2*(t:ℝ)-4)^2+4)/2 by ring, div_div_eq_mul_div, one_mul]

end Broadcast.Grid
end
