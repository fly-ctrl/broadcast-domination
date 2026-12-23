import Broadcast.PeriodicAlgorithm
/-! Section 19. Line balance for an arbitrary specified square
period, and the arithmetic test for a standard pattern. -/
open Finset
noncomputable section
namespace Broadcast.Grid
open Spectrum
variable {n t : ℕ} {T : Set Pt}

theorem BalancedLines.constant (hl : BalancedLines n T) (hp : AxisPeriods n T)
    (hn : 0<n) (ht : 0<t) (hd : n∣2*t) : ConstantRaw t T := by
  have hh {a : ℂ} (ha : Root n a) : Root (2*t) a := by
    obtain ⟨i,hi⟩ := hd
    rw [Root,hi,pow_mul,show a^n=1 from ha,one_pow]
  have hr := repeats_picture hp
  apply same_picture.mp
  apply (same_iff hn (hr.signal t)).mpr
  intro a b ha hb he
  rw [coeff_signal hn hr ha hb]
  by_cases hf : Forbidden a b
  · rw [(balanced_iff hn hp).mp hl a b ha hb he hf,mul_zero]
  · rw [regular_zero ht (hh ha) (hh hb) hf,zero_mul]

theorem fixed_pattern (hn : 0<n) (hp : AxisPeriods n T) :
    ((∃ t, 3≤t ∧ ConstantRaw t T) ↔ BalancedLines n T) ∧
    (BalancedLines n T ↔ ∀ t, 0<t → n∣t → ConstantRaw t T) := by
  have here (hl : BalancedLines n T) (s : ℕ) (hs : 0<s) (hd : n∣s) : ConstantRaw s T :=
    hl.constant hp hn hs (dvd_mul_of_dvd_right hd _)
  have ht : 3≤3*n := by omega
  have hn' : n∣3*n := dvd_mul_left ..
  refine ⟨⟨?_,fun hl => ⟨3*n,ht,here hl _ (by omega) hn'⟩⟩,here,?_⟩
  · rintro ⟨u,hu,hU⟩; exact balanced_any hu hU hn hp
  · intro h; exact balanced_any ht (h _ (by omega) hn') hn hp

theorem cyclic_line (hn : 0<n) (a : ℤ) (u : Pt) :
    LineCounts n (cyclic n a {0}) u ↔ IsCoprime (u.1-a*u.2) (n:ℤ) := by
  constructor
  · intro h
    have he : (0:Pt) ∈ cyclic n a {0} := by simp [cyclic,res]
    have hp : 0 < ∑ i∈range n, bit (cyclic n a {0}) (((-1,0):Pt)+i • u) := by
      rw [h _ 0]
      refine lt_of_lt_of_le ?_ (single_le_sum (f:=fun i => bit (cyclic n a {0})
        ((0:Pt)+i • u)) (by intros;omega) (mem_range.mpr hn))
      simp [bit,he]
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
    have hm : ((-1,0):Pt)+i • u ∈ cyclic n a {0} := by
      by_contra hh; exact hi (if_neg hh)
    simp only [cyclic,res,Set.mem_ofPred_eq,mem_singleton,←Int.dvd_iff_emod_eq_zero] at hm
    obtain ⟨j,hj⟩ := hm
    refine ⟨i,-j,?_⟩
    simp at hj
    linear_combination hj
  · rintro ⟨i,j,hij⟩
    have he : cyclic n a {0}=Strip.strip n a 1 := by
      unfold Strip.strip
      have hm : Ico (0:ℤ) ((1:ℕ):ℤ) = {0} := by ext; simp;omega
      rw [hm]
    rw [he]
    have hg (p : Pt) := Strip.line hn (show 1≤n by omega) a u
      ⟨i,j,by push_cast;rw [mul_comm (n:ℤ)];exact hij.symm⟩ p
    exact fun p q => (hg p).trans (hg q).symm

theorem cyclic_balanced (hn : 0<n) (a : ℤ) :
    BalancedLines n (cyclic n a {0}) ↔ Int.gcd (n:ℤ) (a*(a-1)*(a+1))=1 := by
  rw [BalancedLines,cyclic_line hn,cyclic_line hn,cyclic_line hn,cyclic_line hn,
    ←Int.isCoprime_iff_gcd_eq_one,isCoprime_comm (x:=(n:ℤ)),IsCoprime.mul_left_iff,
    IsCoprime.mul_left_iff]
  simp only [mul_zero,sub_zero,mul_one,zero_sub,mul_neg,sub_neg_eq_add,
    isCoprime_one_left,true_and,show 1-a= -(a-1) by ring,IsCoprime.neg_left_iff,add_comm 1 a]
  tauto

theorem standard_constant (hn : 0<n) (a : ℤ) :
    (∃ t, 3≤t ∧ ConstantRaw t (cyclic n a {0})) ↔
      Int.gcd (n:ℤ) (a*(a-1)*(a+1))=1 :=
  (fixed_pattern hn (strip_axes ..)).1.trans (cyclic_balanced hn a)

open Inverse in
theorem strength_two_exception :
    (∀ p, rawSignal 2 (cyclic 3 1 {0}) p=2) ∧ ¬ BalancedLines 3 (cyclic 3 1 {0}) := by
  constructor
  · intro p
    have hh : ∀ i : Fin 3, recover 3 1 3 (read (blocks 3 1) i.val) 2=2 := by decide +kernel
    have hi := phase_lt (d:=3) (by decide) 1 p
    rw [signal_by_phase (by decide : 0<3),←light_eq hi,light,←predict hi]
    exact hh ⟨_,hi⟩
  · rw [cyclic_balanced (by decide : 0<3)];decide

end Broadcast.Grid
end
