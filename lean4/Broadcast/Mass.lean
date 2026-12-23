import Broadcast.Grid

/-! §2. Exact diamond count, the entire capped-mass formula, and an
unrestricted lower bound by counting on arbitrary finite windows. -/
open Finset
namespace Broadcast.Grid

noncomputable def band (a : ℤ) (i : ℕ) := Icc (a-i) (a+i)

theorem band_card (a : ℤ) (i : ℕ) : (band a i).card = 2*i+1 := by
  rw [band, Int.card_Icc]
  omega

@[simp] theorem mem_band {a x : ℤ} {i : ℕ} : x ∈ band a i ↔ (x-a).natAbs ≤ i := by
  rw [band, mem_Icc]
  omega

noncomputable def diamond (q : Pt) (i : ℕ) : Finset Pt :=
  (band q.1 i ×ˢ band q.2 i).filter fun p => dist p q ≤ i

@[simp] theorem mem_diamond {p q : Pt} {i : ℕ} :
    p ∈ diamond q i ↔ dist p q ≤ i := by
  rw [diamond, mem_filter, mem_product, mem_band, mem_band, dist]
  omega

theorem diamond_card (q : Pt) (i : ℕ) : (diamond q i).card = 2*i*(i+1)+1 := by
  have rows : ∀ n, ∑ x ∈ band q.1 n, (2*(n-(x-q.1).natAbs)+1) = 2*n*(n+1)+1 := by
    intro n
    induction n with
    | zero => simp [band]
    | succ n ih =>
      have hend : band q.1 (n+1) = insert (q.1-(n+1:ℕ)) (insert (q.1+(n+1:ℕ)) (band q.1 n)) := by
        ext x
        simp only [mem_band, mem_insert]
        omega
      rw [hend, sum_insert (by simp only [mem_insert,mem_band]; omega),
        sum_insert (by rw [mem_band]; omega)]
      have hrow : ∑ x ∈ band q.1 n, (2*(n+1-(x-q.1).natAbs)+1) =
          ∑ x ∈ band q.1 n, ((2*(n-(x-q.1).natAbs)+1)+2) := by
        apply sum_congr rfl
        intro x hx
        rw [mem_band] at hx
        omega
      rw [hrow, sum_add_distrib, ih, sum_const, band_card, smul_eq_mul]
      have h₁ : n+1-(q.1-(n+1:ℕ)-q.1).natAbs = 0 := by omega
      have h₂ : n+1-(q.1+(n+1:ℕ)-q.1).natAbs = 0 := by omega
      rw [h₁,h₂]
      ring
  rw [diamond, card_filter, sum_product, ← rows i]
  apply sum_congr rfl
  intro x hx
  rw [mem_band] at hx
  rw [← card_filter, ← band_card q.2]
  congr 1
  ext y
  rw [mem_filter, mem_band, mem_band, dist]
  omega

def mass (t k : ℕ) : ℕ :=
  ∑ j ∈ range k, (2 * (t-(j+1)) * (t-(j+1)+1) + 1)

/-- Capping each individual signal at level k. -/
def capped (t k : ℕ) (p q : Pt) : ℕ := min k (power t p q)

theorem layer {t k : ℕ} (h : k ≤ t) (p q : Pt) :
    capped t k p q = ∑ j ∈ range k, if dist p q ≤ t-(j+1) then 1 else 0 := by
  induction k with
  | zero => simp [capped]
  | succ k ih =>
    rw [sum_range_succ, ← ih (by omega)]
    unfold capped power
    split <;> omega

theorem mass_sum {t k : ℕ} (h : k ≤ t) (s : Finset Pt) (q : Pt) :
    ∑ p ∈ s, capped t k p q ≤ mass t k := by
  simp_rw [layer h]
  rw [sum_comm, mass]
  refine sum_le_sum fun j _ => ?_
  rw [← card_filter, ← diamond_card q]
  exact card_le_card fun p hp => mem_diamond.mpr (mem_filter.mp hp).2

theorem mass_formula {t k : ℕ} (h : k ≤ t) :
    (mass t k : ℝ) = k * ((2*(t:ℝ)-k)^2/2 + ((k:ℝ)^2+2)/6) := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    have he : mass t (k+1) = mass t k + (2*(t-(k+1))*(t-(k+1)+1)+1) := by
      rw [mass, mass, sum_range_succ]
    rw [he, Nat.cast_add, ih (by omega)]
    push_cast [Nat.cast_sub h]
    ring

theorem total_capped {t r k} {p : Pt} {s : Finset Pt}
    (h : r ≤ ∑ q ∈ s, power t p q) (hk : r ≤ k ∨ t ≤ k) :
    r ≤ ∑ q ∈ s, capped t k p q := by
  by_cases h' : ∀ q ∈ s, power t p q ≤ k
  · exact h.trans_eq (sum_congr rfl fun q hq => (min_eq_right (h' q hq)).symm)
  push Not at h'
  obtain ⟨q,hq,hq'⟩ := h'
  refine le_trans ?_ (single_le_sum (f := capped t k p) (by intros; omega) hq)
  unfold capped power
  unfold power at hq'
  omega

theorem window_mass {t r k : ℕ} {T : Set Pt} (hc : Covers t r T)
    (h : k ≤ t) (hk : r ≤ k ∨ t ≤ k) (n : ℕ) :
    (box n).card * r ≤ (sites T (n+t)).card * mass t k := by
  calc
    _ = ∑ _p ∈ box n, r := (sum_const_nat fun _ _ => rfl).symm
    _ ≤ ∑ p ∈ box n, ∑ q ∈ sites T (n+t), capped t k p q :=
        sum_le_sum fun p hp => total_capped (covers_iff_windows.mp hc n p hp) hk
    _ = ∑ q ∈ sites T (n+t), ∑ p ∈ box n, capped t k p q := sum_comm
    _ ≤ ∑ _q ∈ sites T (n+t), mass t k := sum_le_sum fun q _ => mass_sum h _ q
    _ = _ := sum_const_nat fun _ _ => rfl

theorem counting {t r k : ℕ} {T : Set Pt} (hc : Covers t r T)
    (h : k ≤ t) (hk : r ≤ k ∨ t ≤ k) :
    (r:ℝ) / mass t k ≤ density T := by
  by_cases hz : mass t k = 0
  · simpa [hz] using density_nonneg T
  apply le_density t
  intro n
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (r:ℝ)]
  exact_mod_cast window_mass hc h hk n

theorem capped_lower {t r : ℕ} (hr : 0 < r) (h : r ≤ t) :
    2 / ((2*(t:ℝ) - r)^2 + ((r:ℝ)^2+2)/3) ≤ delta t r := by
  apply le_delta (feasible h)
  intro T hT
  refine le_trans (le_of_eq ?_) (counting hT h (Or.inl le_rfl))
  rw [mass_formula h]
  have hpos : (0:ℝ) < r := by positivity
  field_simp
  ring

end Broadcast.Grid
