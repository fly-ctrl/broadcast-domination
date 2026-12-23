import Broadcast.Angles
/-! A nonzero common P value forces equality of both first values
and equality of the sets of unit powers maximizing the norm. -/
noncomputable section
namespace Broadcast.Spectrum

variable {m n j t k : ℕ} {a b c : ℂ}

def Similar (a b : ℂ) := a = b ∨ a = b⁻¹

theorem Similar.value (h : Similar a b) (t : ℕ) : P t a = P t b :=
  h.elim (fun he => congrArg (P t) he) fun he => he ▸ P_inv t b

theorem Similar.symm (h : Similar a b) : Similar b a :=
  h.elim (fun e => .inl e.symm) fun e => .inr (inv_eq_iff_eq_inv.mp e.symm)

theorem Similar.trans (h : Similar a b) (g : Similar b c) : Similar a c := by
  rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> simp [Similar]

theorem Similar.of_power (ha : Root n a) (hb : Root n b) (hk : k.Coprime n)
    (hn : 0 < n) (h : Similar (a^k) (b^k)) : Similar a b := by
  rcases h with e|e
  · exact .inl (ha.back hb hk e hn)
  · rw [← inv_pow] at e
    exact .inr (ha.back hb.inverse hk e hn)

theorem reduce_angle (hm : 1 < m) (ha : IsPrimitiveRoot a m) :
    ∃ j, 0 < j ∧ 2*j ≤ m ∧ Similar a (ζ m^j) := by
  let _ : NeZero m := ⟨by omega⟩
  have hz := primitive (show 0 < m by omega)
  obtain ⟨i,hi,rfl⟩ := hz.eq_pow_of_pow_eq_one ha.pow_eq_one
  have he := ha.ne_one hm
  have hn : i ≠ 0 := fun h => he (h ▸ pow_zero _)
  by_cases h : 2*i ≤ m
  · exact ⟨i,by omega,h,.inl rfl⟩
  · refine ⟨m-i,by omega,by omega,.inr (eq_inv_of_mul_eq_one_left ?_)⟩
    rw [← pow_add,show i+(m-i)=m by omega,hz.pow_eq_one]

theorem max_alt (ht : 0 < t) (hm : 1 < m) (ha : IsPrimitiveRoot a m)
    (hd : ¬m ∣ 2*t) : Similar a (ζ m) ∨ ‖P t a‖ < ‖P t (ζ m)‖ := by
  have hp : 0 < m := by omega
  obtain ⟨j,hj,hu,h⟩ := reduce_angle hm ha
  rcases (show 1 ≤ j from hj).eq_or_lt with rfl | h₀
  · left; simpa using h
  right
  obtain ⟨q,hq,hq',h₁⟩ := choose_close hp hd
  have hf := magnitude ht hp (show 0 < 1 by omega) (by omega) h₁
  rw [pow_one,Nat.cast_one,one_mul] at hf
  rw [h.value,magnitude ht hp hj hu h₁,hf]
  exact first_strict h₀ hq (angle_pos hp) (half_turn hp hu) (half_turn hp hq')

theorem peak_bound (ht : 0 < t) (hm : 1 < m) (ha : IsPrimitiveRoot a m)
    (hd : ¬m ∣ 2*t) : ‖P t a‖ ≤ ‖P t (ζ m)‖ :=
  (max_alt ht hm ha hd).elim (fun h => le_of_eq (congrArg norm (h.value t))) LT.lt.le

theorem divide_iff (ht : 0 < t) (hm : 1 < m) (ha : IsPrimitiveRoot a m) :
    P t a = 0 ↔ m ∣ 2*t :=
  (P_zero_iff ht (ha.ne_zero (by omega)) (ha.ne_one hm)).trans (ha.pow_eq_one_iff_dvd _)

theorem peak_le (ht : 0 < t) (hm : 1 < m) (hn : 1 < n)
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b n)
    (he : P t a = P t b) (hd : ¬ n ∣ 2*t) : ‖P t (ζ m)‖ ≤ ‖P t (ζ n)‖ := by
  have hp : 0 < m*n := Nat.mul_pos (by omega) (by omega)
  obtain ⟨k,hk,hu⟩ := align hp (dvd_mul_right ..) ha
  have e := conjugate hp hk (Root.extend ha.pow_eq_one (dvd_mul_right ..))
    (Root.extend hb.pow_eq_one (dvd_mul_left ..)) he
  rw [hu] at e
  rw [e]
  exact peak_bound ht hn (hb.pow_of_coprime _ (hk.of_dvd_right (dvd_mul_left ..))) hd

theorem match_first (ht : 0 < t) (hm : 1 < m) (hn : 1 < n)
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b n) (he : P t a = P t b)
    (hd : ¬ m ∣ 2*t) (hf : ¬ n ∣ 2*t) :
    P t (ζ m) = P t (ζ n) ∧ (m = n → Similar a b) := by
  have hp : 0 < m*n := Nat.mul_pos (by omega) (by omega)
  have ha' := Root.extend ha.pow_eq_one (dvd_mul_right m n)
  have hb' := Root.extend hb.pow_eq_one (dvd_mul_left n m)
  obtain ⟨k,hk,hu⟩ := align hp (dvd_mul_right ..) ha
  have e := conjugate hp hk ha' hb' he
  rw [hu] at e
  have hbound := peak_le ht hn hm hb ha he.symm hd
  rw [e] at hbound
  have hh := (max_alt ht hn (hb.pow_of_coprime k (hk.of_dvd_right (dvd_mul_left ..))) hf).resolve_right
    (not_lt_of_ge hbound)
  refine ⟨e.trans (hh.value t),fun h => Similar.of_power ha' hb' hk hp ?_⟩
  rw [hu,h]
  exact hh.symm

def Restricted (m g : ℕ) := ∀ i : ℕ, i.Coprime m → i ≡ 1 [MOD g] →
  i ≡ 1 [MOD m] ∨ m ∣ i+1

theorem restricted (ht : 0 < t) (hm : 1 < m) (hn : 1 < n)
    (he : P t (ζ m) = P t (ζ n)) (hd : ¬m ∣ 2*t) : Restricted m (m.gcd n) := by
  intro i hi hg
  obtain ⟨k,hki,hk1⟩ := Nat.chineseRemainder' hg
  have hm' : 0 < m := by omega
  have hn' : 0 < n := by omega
  have hc : k.Coprime m := hki.gcd_eq.trans hi
  have hc' : k.Coprime n := hk1.gcd_eq.trans (Nat.coprime_one_left n)
  have hz : Root m (ζ m) := (primitive hm').pow_eq_one
  have hw : Root n (ζ n) := (primitive hn').pow_eq_one
  have e := conjugate (Nat.mul_pos hm' hn') (hc.mul_right hc')
    (hz.extend (dvd_mul_right ..)) (hw.extend (dvd_mul_left ..)) he
  rw [hz.modEq hm' hki,hw.modEq hn' hk1,pow_one,← he] at e
  have hh := (max_alt ht hm ((primitive hm').pow_of_coprime i hi) hd).resolve_right
    (by rw [e]; exact lt_irrefl _)
  rcases hh with h|h
  · left
    have hpos : i ≥ 1 := by
      by_contra! hl
      have hh := hi.gcd_eq_one
      rw [show i = 0 by omega,Nat.gcd_zero_left] at hh; omega
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' hpos,← (primitive hm').pow_eq_one_iff_dvd]
    apply mul_right_cancel₀ ((primitive hm').ne_zero hm'.ne')
    rw [one_mul,← pow_succ,Nat.sub_add_cancel hpos,h]
  · right
    rw [← (primitive hm').pow_eq_one_iff_dvd,pow_succ,h]
    exact inv_mul_cancel₀ ((primitive hm').ne_zero hm'.ne')

end Broadcast.Spectrum
end
