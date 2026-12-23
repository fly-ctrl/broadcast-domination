import Broadcast.RawArithmetic
/-! Section 19, including demands above the strength. -/
noncomputable section
namespace Broadcast.Grid
variable {t r : ℕ}

theorem raw_lower_mass (hr : r≤mass t t) : (r:ℝ)/mass t t ≤ delta t r :=
  le_delta (covers_univ_mass hr) fun _ hu => counting hu le_rfl (.inr le_rfl)

theorem raw_criterion (ht : 3≤t) (hr : r≤mass t t) :
    delta t r=(r:ℝ)/mass t t ↔ (2*t^2+1)/Nat.gcd 3 (2*t^2+1) ∣ r := by
  rw [raw_factor]
  constructor
  · intro he
    obtain ⟨S,hS⟩ := infimum_perfect le_rfl (.inr le_rfl) (by omega) (covers_univ_mass hr) he
    exact raw_integral (T:=S) ht (fun p => (receipt_raw t S p).symm.trans (hS p))
  · rintro ⟨u,hu⟩
    obtain ⟨_,hc,hd⟩ := raw_attain ht hr hu
    exact le_antisymm ((delta_le hc).trans_eq hd) (raw_lower_mass hr)

theorem raw_strict (ht : 3≤t) (hr : 0<r) (hrt : r≤t) :
    (r:ℝ)/mass t t < delta t r := by
  have hl : 3*r < 2*t^2+1 := by nlinarith
  have hm : r≤mass t t := by nlinarith [raw_integer t]
  apply lt_of_le_of_ne (raw_lower_mass hm)
  intro he
  have hd := (raw_factor t r).mp ((raw_criterion ht hm).mp he.symm)
  exact hl.not_ge (Nat.le_of_dvd (by omega) hd)

theorem raw_exact_signal (ht : 3≤t) (hr : r≤mass t t) :
    delta t r=(r:ℝ)/mass t t ↔ ∃ T, ∀ p, rawSignal t T p=r := by
  rw [raw_criterion ht hr,raw_factor]
  constructor
  · rintro ⟨u,hu⟩; exact ⟨_,(raw_attain ht hr hu).1⟩
  · rintro ⟨T,hT⟩; exact raw_integral ht hT

end Broadcast.Grid
end
