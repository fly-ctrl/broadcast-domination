import Broadcast.Debt
/-! Optimization in the first family, including all lower width
sums and the special full product 24 at demand twelve. -/
namespace Broadcast.Grid.Index
variable {t r : ℕ} {p q z w b x : ℤ}

theorem First.criterion (h : First t r p q z w) (hb : q+z=2*b) :
    Eligible p q z w ↔ Int.gcd ((D t r-q)/2) b=1 ∨ Int.gcd ((D t r-z)/2) b=1 := by
  obtain ⟨rfl,rfl,_,_,_,hq,hz⟩ := h
  rw [Eligible,show (D t r+z)/2=b+1*((D t r-q)/2) by omega,
      show (D t r+q)/2=b+1*((D t r-z)/2) by omega,gcd_shift,Int.gcd_comm (b+1*((D t r-z)/2)),
      gcd_shift]

theorem full_bound (hr : 2 ≤ r) (hs : q+z=2*half r) (hx : D t r-q=2*x)
    (hc : Int.gcd x (half r)=1) : (D t r)^2+q*z ≤ S₁ t r := by
  have he : raw t r ≤ (D t r-half r-2*x)^2 := (near_x t r).sq hc
  rw [S₁_eq,ideal]
  have hh : D t r-half r-2*x=q-half r := by omega
  rw [hh] at he
  have hp : z=2*half r-q := by omega
  rw [hp]
  linarith only [full_cost hr t,he]

theorem First.standard_bound (h : First t r p q z w) (hr : 2 ≤ r) (he : Eligible p q z w) :
    H p q z w ≤ S₁ t r := by
  rw [h.score]
  by_cases hf : q+z=2*half r
  · rcases (h.criterion hf).mp he with ha|hb
    · apply full_bound hr hf _ ha
      have := h.2.2.2.2.2.1
      unfold D; omega
    · rw [mul_comm q z]
      apply full_bound hr (q:=z) (z:=q) (by omega) _ hb
      have := h.2.2.2.2.2.2
      unfold D; omega
  · obtain ⟨_,_,h₁,h₂,hs,hq,hz⟩ := h
    unfold half at hf
    have hp := product_bound (r:=r-2) (a:=q.toNat) (b:=z.toNat) (by omega) (by omega) (by omega)
    have hx : q*z ≤ (F (r-2):ℤ) := by
      simpa [Int.toNat_of_nonneg h₁,Int.toNat_of_nonneg h₂] using Int.ofNat_le.mpr hp
    rw [S₁_eq,ideal]
    linarith only [hx,below hr t]

theorem consecutive_five (x : ℤ) : Int.gcd x 5=1 ∨ Int.gcd (x-1) 5=1 := by
  have h (v : ℤ) : Int.gcd v 5=1 ↔ Int.gcd (v%5) 5=1 := by
    nth_rw 1 [show v=v%5+(v/5)*5 by rw [mul_comm,Int.emod_add_mul_ediv]]
    exact gcd_slip ..
  rw [h x,h (x-1)]
  have hh : (x-1)%5=(x%5-1)%5 := by omega
  rw [hh]
  generalize he : x%5=a
  have ha : 0 ≤ a := by omega
  have hb : a ≤ 4 := by omega
  interval_cases a <;> decide

theorem first_exists (h : Range t r) :
    ∃ q z, First t r (D t r) q z (D t r) ∧ Eligible (D t r) q z (D t r) ∧
      H (D t r) q z (D t r)=S₁ t r := by
  by_cases he : six t r
  · have hr := he.1
    subst r
    have hf : First t 12 (D t 12) 4 6 (D t 12) := by simp [First]
    refine ⟨4,6,hf,?_,?_⟩
    · rw [hf.criterion (b:=5) (by decide)]
      convert consecutive_five ((D t 12-4)/2) using 2
      all_goals first | rfl | (congr 1; omega)
    · rw [hf.score,S₁,firstScore,if_pos he]; norm_num
  let q := D t r-2*X t r
  let z := 2*half r-q
  have hm : 0 ≤ half r := by unfold half; omega
  have hc := safe₁ h.hr t
  rw [S₁,firstScore,if_neg he,ideal] at hc
  have hb : (q-half r)^2 ≤ (half r)^2 := by unfold q; linarith only [hc]
  rw [sq_le_sq,abs_of_nonneg hm,abs_le] at hb
  have hf : First t r (D t r) q z (D t r) := by
    simp only [First,z,q,half,D]
    dsimp only [q,half,D] at hb
    exact ⟨trivial,trivial,by omega,by omega,by omega,by omega,by omega⟩
  refine ⟨q,z,hf,?_,?_⟩
  · rw [hf.criterion (b:=half r) (by unfold z; omega)]
    left; rw [show (D t r-q)/2=X t r by unfold q; omega]
    exact (near_x t r).1
  · rw [hf.score,S₁,firstScore,if_neg he,ideal]
    unfold z q; ring

theorem attain_S₁ (h : Range t r) :
    ∃ T, Standard T ∧ Covers t r T ∧ density T = 2/(S₁ t r:ℝ) := by
  obtain ⟨q,z,hf,he,hh⟩ := first_exists h
  obtain ⟨_,_,hq,hz,hs,ha,hb⟩ := hf
  have hp : Parity (D t r) q z (D t r) := by constructor <;> unfold D <;> omega
  have hu : 0 < H (D t r) q z (D t r) := by
    rw [hh]; exact lt_of_lt_of_le (by have := h.dpos; positivity) (safe₁ h.hr t)
  rw [← hh]
  exact realizer hp hu he ((gap_family h hz hq (by omega) hb ha).2.1)

end Broadcast.Grid.Index
