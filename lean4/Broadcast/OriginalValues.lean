import Broadcast.OriginalModels
import Broadcast.Exact4
import Broadcast.LongPlane
import Broadcast.LongGrid
/-! The original sets of costs have actual least elements in A's
long range and throughout B's feasible range. These statements
also supply witnesses without appealing to abstract infima. -/
open scoped ENNReal
noncomputable section
namespace Broadcast.Text
variable {t r : ℕ} {d : ℝ}

theorem grid_values (t r : ℕ) (d : ℝ) :
    d ∈ gridValues t r ↔ ∃ T, Grid.Covers t r T ∧ Grid.density T=d := by
  simp only [gridValues,Set.mem_ofPred_eq,grid_iff,upper_eq]

theorem plane_values {s : ℝ} (hs : 0≤s) (v : ℝ) (d : ℝ≥0∞) :
    d ∈ planeValues s v ↔ ∃ T, Plane.Local T ∧ Plane.Covers s v T ∧ Plane.density T=d := by
  simp only [planeValues,Set.mem_ofPred_eq,plane_iff hs,upperPlane_eq,and_assoc]

theorem grid_minimum (he : Grid.delta t r=d) (hw : d∈gridValues t r) :
    IsLeast (gridValues t r) d := by
  refine ⟨hw,?_⟩
  intro c hc
  obtain ⟨T,hT,rfl⟩ := (grid_values ..).mp hc
  exact he.symm.le.trans (Grid.delta_le hT)

theorem plane_minimum {s v : ℝ} {c : ℝ≥0∞} (hs : 0≤s)
    (he : Plane.delta s v=c) (hw : c∈planeValues s v) :
    IsLeast (planeValues s v) c := by
  refine ⟨hw,?_⟩
  intro d hd
  obtain ⟨T,hl,hT,rfl⟩ := (plane_values hs ..).mp hd
  exact he.symm.le.trans (Plane.delta_le hl hT)

def bonus (r : ℕ) : ℤ :=
  let m := (r:ℤ)/2
  if (2:ℤ) ∣ m-r then m^2 else m^2-1

theorem bonus_eq (hr : 2≤r) : bonus r=(Grid.F r:ℤ) := by
  have hp : 1≤(r/2)^2 := Nat.one_le_pow _ _ (by omega)
  unfold bonus Grid.F
  have hm : (r:ℤ)/2=((r/2:ℕ):ℤ) := by omega
  rw [hm]
  dsimp only
  split_ifs <;> simp only [Int.natCast_sub hp,Int.natCast_pow,Int.natCast_one] <;> omega

theorem grid_attain (hr : 2≤r) (ht : r≤t) :
    2/((2*(t:ℝ)-r)^2+Grid.F r)∈gridValues t r := by
  obtain ⟨a,b,hab,ha,hb,hf⟩ := Grid.F_widths hr
  rw [←hf,Nat.cast_mul,grid_values]
  exact ⟨_,Grid.construct (by omega) ht hab ha hb⟩

theorem A_grid (hr : 2≤r) (ht : r≤t) :
    let d := 2/((2*(t:ℝ)-r)^2+bonus r)
    d ∈ gridValues t r ∧ (80*(r:ℤ) ≤ 2*t-r → IsLeast (gridValues t r) d) := by
  dsimp only
  rw [bonus_eq hr,Int.cast_natCast]
  exact ⟨grid_attain hr ht,fun h => grid_minimum (Grid.exact_A hr (by omega)) (grid_attain hr ht)⟩

theorem A_plane {t r : ℝ} (hr : 0<r) (ht : r≤t) :
    let d := ENNReal.ofReal (2/((2*t-r)^2+r^2/4))
    d ∈ planeValues t r ∧ (80*r ≤ 2*t-r → IsLeast (planeValues t r) d) := by
  have h : Plane.Gap.Good t r (2*t-r) (r/2) (r/2) :=
    ⟨rfl,hr,ht,by linarith,by linarith,by linarith⟩
  have hw : ENNReal.ofReal (2/((2*t-r)^2+r^2/4)) ∈ planeValues t r := by
    rw [show r^2/4=(r/2)*(r/2) by ring,plane_values (hr.le.trans ht)]
    exact ⟨_,Plane.lattice_local (Plane.Gap.det_ne h),Plane.Gap.covers h,Plane.Gap.exact_density h⟩
  exact ⟨hw,fun hd => plane_minimum (hr.le.trans ht) (Plane.exact_A hr hd) hw⟩

theorem B :
    (∀ T, ¬ onGrid 1 3 T ∧ ¬ onGrid 1 4 T) ∧
    IsLeast (gridValues 2 3) (1/2) ∧ IsLeast (gridValues 3 3) (3/17) ∧
    (∀ t : ℕ, 4≤t → IsLeast (gridValues t 3) (1/(2*(t:ℝ)^2-6*t+5))) ∧
    IsLeast (gridValues 2 4) (2/3) ∧ IsLeast (gridValues 3 4) (2/9) ∧
    (∀ t : ℕ, 4≤t → IsLeast (gridValues t 4) (1/(2*((t:ℝ)-2)^2+2))) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := Grid.numerical_B
  refine ⟨by simpa only [grid_iff] using h₁,grid_minimum h₂ ((grid_values ..).mpr ⟨_,Grid.mod4⟩),
    grid_minimum h₃ ((grid_values ..).mpr ⟨_,Grid.mod17⟩),fun t ht => grid_minimum (h₄ t ht) ?_,
    grid_minimum h₅ ((grid_values ..).mpr ⟨_,Grid.mod3⟩),
    grid_minimum h₆ ((grid_values ..).mpr ⟨_,Grid.mod9⟩),fun t ht => grid_minimum (h₇ t ht) ?_⟩
  · have hw := grid_attain (by decide : 2≤3) (show 3≤t by omega)
    rw [show Grid.F 3=1 by decide] at hw
    push_cast at hw
    rw [show 2*(t:ℝ)^2-6*t+5 = ((2*(t:ℝ)-3)^2+1)/2 by ring,div_div_eq_mul_div,one_mul]
    exact hw
  · have hw := grid_attain (by decide : 2≤4) ht
    rw [show Grid.F 4=4 by decide] at hw
    push_cast at hw
    rw [show 2*((t:ℝ)-2)^2+2 = ((2*(t:ℝ)-4)^2+4)/2 by ring,div_div_eq_mul_div,one_mul]
    exact hw

end Broadcast.Text
end
