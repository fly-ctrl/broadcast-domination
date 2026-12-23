import Broadcast.Peak
/-! Elementary substitute for the totient classification. For every
prime factor p of m/g, test the two candidates 1+d and 1+2d with
d=m/p. The small-g case has explicit nontrivial units as well. -/
noncomputable section
namespace Broadcast.Spectrum

variable {m g i d p : ℕ}

theorem Restricted.large (h : Restricted m g) (hg : 2 < g) (hd : g ∣ m)
    (hi : i.Coprime m) (hc : i ≡ 1 [MOD g]) : i ≡ 1 [MOD m] := by
  refine (h i hi hc).resolve_right (fun he => ?_)
  have h₂ : g ∣ 1+1 := ((hc.add_right 1).dvd_iff (dvd_refl g)).mp (hd.trans he)
  exact hg.not_ge (Nat.le_of_dvd (by decide) h₂)

theorem Restricted.obstruction (hg : 2 < g) (hd : g ∣ d) (hd' : 0 < d)
    (hp : p.Prime) (h : Restricted (d*p) g) (i : ℕ) (hi : 0 < i) (hl : i < p) :
    p ∣ 1+d*i := by
  by_contra he
  have hc : (1+d*i).Coprime (d*p) :=
    ((Nat.coprime_add_mul_left_left ..).mpr (Nat.coprime_one_left d)).mul_right
      (hp.coprime_iff_not_dvd.mpr he).symm
  have hv : 1+d*i ≡ 1 [MOD g] :=
    Nat.ModEq.symm ((Nat.modEq_iff_dvd' (by omega)).mpr (by simpa using hd.mul_right i))
  have hz := (Nat.modEq_iff_dvd' (by omega)).mp
    (h.large hg (hd.trans (dvd_mul_right ..)) hc hv).symm
  rw [Nat.add_sub_cancel_left,Nat.mul_dvd_mul_iff_left hd'] at hz
  exact hl.not_ge (Nat.le_of_dvd hi hz)

theorem Restricted.prime (hg : 2 < g) (hd : g ∣ d) (hd' : 0 < d)
    (hp : p.Prime) (h : Restricted (d*p) g) : p = 2 ∧ ¬ 2 ∣ d := by
  have h₂ := hp.two_le
  have he := h.obstruction hg hd hd' hp 1 (by decide) h₂
  rw [Nat.mul_one] at he
  have hx : ¬ p ∣ d := fun h' => hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_left h').mp he))
  have hz : p = 2 := by
    by_contra hne
    have hh := h.obstruction hg hd hd' hp 2 (by decide) (by omega)
    rw [show 1+d*2=1+d+d by omega] at hh
    exact hx ((Nat.dvd_add_right he).mp hh)
  exact ⟨hz,hz ▸ hx⟩

theorem Restricted.classify_large (h : Restricted m g) (hg : 2 < g)
    (hm : 0 < m) (hd : g ∣ m) : m = g ∨ m = 2*g := by
  obtain ⟨k,rfl⟩ := hd
  by_cases he : k = 1
  · simp [he]
  obtain ⟨p,hp,a,ha⟩ := Nat.exists_prime_and_dvd he
  rw [ha,Nat.mul_left_comm g p a,mul_comm p,mul_assoc,← mul_assoc] at hm h ⊢
  have hh := h.prime hg (dvd_mul_right ..) (Nat.pos_of_mul_pos_right hm) hp
  rw [hh.1,mul_comm _ 2]
  right
  have hu : a = 1 := by
    by_contra hn
    obtain ⟨q,hq,b,rfl⟩ := Nat.exists_prime_and_dvd hn
    rw [mul_comm q b,← mul_assoc,mul_right_comm _ q p] at h hm
    have he' := h.prime hg (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
      (Nat.pos_of_mul_pos_right hm) hq
    exact hh.2 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (show 2 ∣ q by rw [he'.1]) _) _)
  rw [hu,mul_one]

theorem Restricted.no_unit (h : Restricted m g) (hg : 0 < g) (hl : g ≤ 2) (hd : g ∣ m)
    (hi : i.Coprime m) (hu : 1 < i) (hv : i+1 < m) : False := by
  have he : i ≡ 1 [MOD g] := by
    have hx := hi.of_dvd_right hd
    interval_cases g
    · unfold Nat.ModEq; omega
    · rw [Nat.coprime_two_right] at hx
      obtain ⟨k,hk⟩ := hx
      unfold Nat.ModEq; omega
  rcases h i hi he with h'|h'
  · unfold Nat.ModEq at h'
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h'
    omega
  · exact hv.not_ge (Nat.le_of_dvd (by omega) h')

theorem Restricted.classify_small (h : Restricted m g) (hg : 0 < g) (hl : g ≤ 2)
    (hd : g ∣ m) (hm : 2 < m) : m = 3 ∨ m = 4 ∨ m = 6 := by
  by_cases ho : 2 ∣ m
  · obtain ⟨d,rfl⟩ := ho
    by_cases he : 2 ∣ d
    · by_cases hl' : d ≤ 2
      · omega
      have hi : (d+1).Coprime (2*d) :=
        (Nat.coprime_two_right.mpr ⟨d/2,by omega⟩).mul_right
          (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left d))
      exact (h.no_unit hg hl hd hi (by omega) (by omega)).elim
    · by_cases hl' : d ≤ 3
      · omega
      have hi : (d+2).Coprime (2*d) :=
        (Nat.coprime_two_right.mpr ⟨d/2+1,by omega⟩).mul_right
          (Nat.coprime_self_add_left.mpr (Nat.coprime_two_left.mpr ⟨d/2,by omega⟩))
      exact (h.no_unit hg hl hd hi (by omega) (by omega)).elim
  · have hi : Nat.Coprime 2 m := Nat.coprime_two_left.mpr ⟨m/2,by omega⟩
    by_cases h₁ : m = 3
    · exact .inl h₁
    exact (h.no_unit hg hl hd hi (by decide) (by omega)).elim

end Broadcast.Spectrum
end
