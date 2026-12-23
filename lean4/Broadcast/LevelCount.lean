import Broadcast.FreeCover
/-! Density from a fixed number of visits in a finite translated test.
In particular the tests need not be rectangular in Cartesian coordinates. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid

theorem stencil_density {T : Set Pt} {l d c k : ℕ} (hl : 0<l) (hd : 0<d)
    (f : ℕ → ℕ → Pt) (hf : ∀ j < l, ∀ i < d, f j i ∈ box k)
    (h : ∀ p : Pt, (∑ j ∈ range l, ∑ i ∈ range d, if p+f j i ∈ T then (1:ℕ) else 0) = c) :
    density T = (c:ℝ)/(l*d) := by
  have he (n : ℕ) : ∑ j ∈ range l, ∑ i ∈ range d, visits T (f j i) n = (box n).card*c := by
    unfold visits
    simp_rw [sum_comm (s:=range d) (t:=box n)]
    rw [sum_comm]
    exact sum_const_nat (fun p _ => h p)
  have hp : (0:ℝ) < l*d := by positivity
  apply le_antisymm
  · apply density_le k
    intro n
    have hh := sum_le_sum (s:=range l) fun j hj => sum_le_sum (s:=range d) fun i hi =>
      (visits_move T 0 (hf j (mem_range.mp hj) i (mem_range.mp hi)) n).2
    simp only [visits_zero,zero_add,sum_const,smul_eq_mul,card_range,he] at hh
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm (c:ℝ),mul_comm ((sites T n).card:ℝ),mul_assoc]
    exact_mod_cast hh
  · apply le_density k
    intro n
    have hh := sum_le_sum (s:=range l) fun j hj => sum_le_sum (s:=range d) fun i hi =>
      (visits_move T 0 (hf j (mem_range.mp hj) i (mem_range.mp hi)) n).1
    simp only [visits_zero,zero_add,sum_const,smul_eq_mul,card_range,he] at hh
    rw [div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm (c:ℝ),mul_comm ((sites T (n+k)).card:ℝ),mul_assoc]
    exact_mod_cast hh

def visitsAlong (b : Bool) (T : Set Pt) (d : ℕ) (x l : ℤ) : ℕ :=
  ∑ i ∈ range d, if strand b (x+i) l ∈ T then (1:ℕ) else 0

theorem visits_iff {d : ℕ} {b : Bool} {T : Set Pt} {l a : ℤ}
    (hd : 0 < d) (ha : ∀ y, strand b y l ∈ T ↔ y%d=a%d) (x : ℤ) :
    visitsAlong b T d x l = 1 := by
  let j := ((a-x)%d).toNat
  have hj : (j:ℤ) = (a-x)%d := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hj' : j ∈ range d := mem_range.mpr (by
    have := Int.emod_lt_of_pos (a-x) (show 0 < (d:ℤ) by omega)
    omega)
  have hh (i : ℕ) (hi : i ∈ range d) : strand b (x+i) l ∈ T ↔ i=j := by
    have he : (i:ℤ) = (i:ℤ)%d := by
      rw [mem_range] at hi
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rw [ha]
    change x+i ≡ a [ZMOD (d:ℤ)] ↔ i=j
    rw [show x+i ≡ a [ZMOD (d:ℤ)] ↔ (i:ℤ) ≡ a-x [ZMOD (d:ℤ)] by
      rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,show a-(x+i)=a-x-i by ring]]
    change (i:ℤ)%d = (a-x)%d ↔ _
    rw [← he,← hj];omega
  unfold visitsAlong
  rw [sum_eq_single_of_mem j hj',if_pos ((hh _ hj').mpr rfl)]
  exact fun i hi hne => if_neg (fun h => hne ((hh _ hi).mp h))

theorem visits_none {b : Bool} {T : Set Pt} {l : ℤ} (ha : ¬ Occupied b T l)
    (x : ℤ) (d : ℕ) : visitsAlong b T d x l = 0 :=
  sum_eq_zero fun _ _ => if_neg (fun h => ha ⟨_,h⟩)

end Broadcast.Grid
end
