import Broadcast.Torus

/-! A function on a period cell is constant iff its nonconstant
coefficients vanish. Apply the equivalence to line projections and
to the raw signal. -/
open Finset
noncomputable section
namespace Broadcast.Spectrum
open Grid Raw

def Same (f : Array2) := ∀ p q, f p = f q
def Nontriv (a b : ℂ) := a ≠ 1 ∨ b ≠ 1
def Forbidden (a b : ℂ) := a = 1 ∨ b = 1 ∨ a = b ∨ a*b = 1

variable {n : ℕ} {a b : ℂ} {f : Array2}

theorem Repeats.translate (h : Repeats n f) (d : Pt) : Repeats n (fun p => f (p+d)) := by
  intro p q
  dsimp only
  rw [add_right_comm,h]

theorem freq_invariant (hn : 0 < n) (hf : Repeats n f) (d : Pt)
    (hh : ∀ a b, Root n a → Root n b → coeff n a b f ≠ 0 → χ a b (-d) = 1) (p : Pt) :
    f (p+d) = f p := by
  apply sub_eq_zero.mp
  refine separation (f := fun q => f (q+d)-f q) hn ?_ ?_ p
  · intro x y
    exact congrArg₂ (· - ·) (hf.translate d x y) (hf x y)
  · intro a b ha hb
    rw [coeff_sub,coeff_shift hn ha hb hf]
    by_cases he : coeff n a b f = 0
    · simp [he]
    · rw [hh a b ha hb he,one_mul,sub_self]

theorem same_iff (hn : 0 < n) (hf : Repeats n f) :
    Same f ↔ ∀ a b, Root n a → Root n b → Nontriv a b → coeff n a b f = 0 := by
  constructor
  · intro hs a b ha hb ht
    by_contra he
    have h (d : Pt) : χ a b d = 1 := by
      have hu := coeff_shift hn ha hb hf (-d)
      rw [show (fun p => f (p+ -d)) = f from funext fun p => hs _ _,neg_neg] at hu
      exact mul_right_cancel₀ he (by rw [← hu,one_mul])
    rcases ht with h₁|h₂
    · exact h₁ (by simpa [χ] using h (1,0))
    · exact h₂ (by simpa [χ] using h (0,1))
  · intro hs p q
    have hh := freq_invariant hn hf (p-q) (by
      intro a b ha hb he
      by_cases h₁ : a = 1
      · by_cases h₂ : b = 1
        · simp [χ,h₁,h₂]
        · exact (he (hs _ _ ha hb (.inr h₂))).elim
      · exact (he (hs _ _ ha hb (.inl h₁))).elim) q
    simpa using hh

def transform (t : ℕ) (a b : ℂ) := ∑ v ∈ radius t, (kernel t v:ℂ)*χ a b v
def signal (t : ℕ) (f : Array2) : Array2 :=
  fun p => ∑ v ∈ radius t, (kernel t v:ℂ)*f (p+v)

theorem neg_sum {M : Type*} [AddCommMonoid M] (t : ℕ) (F : Pt → M) :
    ∑ v ∈ radius t, F (-v) = ∑ v ∈ radius t, F v := by
  refine sum_bij' (fun v _ => -v) (fun v _ => -v) ?_ ?_ ?_ ?_ ?_
  · intro v hv; simpa [radius,Grid.dist] using hv
  · intro v hv; simpa [radius,Grid.dist] using hv
  · intros; simp
  · intros; simp
  · intros; rfl

theorem Repeats.signal (h : Repeats n f) (t : ℕ) : Repeats n (signal t f) := by
  intro p q
  simp only [Spectrum.signal,add_right_comm p (n • q),h _ _]

theorem coeff_signal (hn : 0 < n) (hf : Repeats n f) (ha : Root n a) (hb : Root n b) (t : ℕ) :
    coeff n a b (signal t f) = transform t a b * coeff n a b f := by
  have h (v : Pt) : (∑ p ∈ cell n, χ a b p * ((kernel t v:ℂ)*f (p+v))) =
      (kernel t v:ℂ) * (χ a b (-v) * coeff n a b f) := by
    rw [← coeff_shift hn ha hb hf,coeff,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  have he : ∑ v ∈ radius t, (kernel t v:ℂ)*χ a b (-v) = transform t a b := by
    simpa [kernel,power,Grid.dist,transform] using neg_sum t (fun v => (kernel t v:ℂ)*χ a b v)
  conv_lhs => rw [coeff]; simp only [signal,mul_sum]
  rw [sum_comm,← he,sum_mul]
  apply sum_congr rfl
  intro v _
  rw [h,mul_assoc]

def project (n : ℕ) (f : Array2) (d : Pt) : Array2 :=
  fun p => ∑ i ∈ range n, f (p+i • d)

theorem Repeats.project (hf : Repeats n f) (d : Pt) : Repeats n (project n f d) := by
  intro p q
  simp only [Spectrum.project,add_right_comm p (n • q),hf _ _]

theorem chi_smul (ha : a ≠ 0) (hb : b ≠ 0) (d : Pt) (i : ℕ) :
    χ a b (i • d) = (χ a b d)^i := by
  induction i with
  | zero => simp [χ]
  | succ i ih => rw [add_smul,one_smul,chi_add ha hb,ih,pow_succ]

theorem project_coeff (hn : 0 < n) (hf : Repeats n f) (ha : Root n a) (hb : Root n b)
    (d : Pt) : coeff n a b (project n f (-d)) =
    (if χ a b d = 1 then (n:ℂ) else 0) * coeff n a b f := by
  have hh : Root n (χ a b d) := by
    rw [Root,← chi_smul (ha.nz hn) (hb.nz hn)]
    simpa [χ] using chi_period hn ha hb 0 d
  have he : ∑ i ∈ range n, (χ a b d)^i = if χ a b d = 1 then (n:ℂ) else 0 := by
    split
    next h => simp [h]
    next h => exact geometric hh h
  conv_lhs => rw [coeff]; simp only [project,mul_sum]
  rw [sum_comm,← he,sum_mul]
  apply sum_congr rfl
  intro i _
  change coeff n a b (fun p => f (p+i • (-d))) = _
  rw [coeff_shift hn ha hb hf,smul_neg,neg_neg,chi_smul (ha.nz hn) (hb.nz hn)]

theorem projection (hn : 0 < n) (hf : Repeats n f) (d : Pt) :
    Same (project n f (-d)) ↔
    ∀ a b, Root n a → Root n b → Nontriv a b → χ a b d = 1 → coeff n a b f = 0 := by
  rw [same_iff hn (hf.project _)]
  constructor
  · intro h a b ha hb ht he
    specialize h a b ha hb ht
    rw [project_coeff hn hf ha hb,if_pos he] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hn.ne')
  · intro h a b ha hb ht
    rw [project_coeff hn hf ha hb]
    split
    next he => rw [h _ _ ha hb ht he,mul_zero]
    next => rw [zero_mul]

end Broadcast.Spectrum
end
