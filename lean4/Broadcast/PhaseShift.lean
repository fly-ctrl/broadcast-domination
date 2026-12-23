import Broadcast.FreeDensity
/-! Bi-infinite phase lifting. Across a bit period the phase changes
by a constant modulo three. Three periods suffice for its return. -/
open Finset
namespace Broadcast.Grid
variable {h : ℤ → Bool} {a : ℤ → ℤ} {n : ℤ}

def integralStep (d : ℤ → ℤ) : ℤ → ℤ
  | .ofNat j => ∑ i ∈ range j, d i
  | .negSucc j => -∑ i ∈ range (j+1), d (-i-1)

theorem integralStep_spec (d : ℤ → ℤ) (j : ℤ) :
    integralStep d (j+1) = integralStep d j + d j := by
  cases j with
  | ofNat i =>
    rw [show Int.ofNat i + 1=Int.ofNat (i+1) by rfl]
    simp [integralStep,sum_range_succ]
  | negSucc i =>
    cases i with
    | zero =>
      rw [show Int.negSucc 0 + 1=Int.ofNat 0 by rfl,integralStep,integralStep]
      simp [Int.negSucc_eq]
    | succ i =>
      rw [show Int.negSucc (i+1)+1=Int.negSucc i by omega,integralStep,integralStep,
          sum_range_succ (n:=i+1)]
      rw [show -(↑(i+1:ℕ):ℤ)-1=Int.negSucc (i+1) by omega]
      omega

theorem all_bits (h : ℤ → Bool) (c : ℤ) : ∃ a, Phases h a ∧ a 0=c := by
  let d := fun i => digit (h i)+digit (h (i+1))-1
  refine ⟨fun i => c + integralStep d i,?_,?_⟩
  · intro i
    dsimp only
    rw [integralStep_spec]
    unfold d;omega
  · change c+integralStep d (Int.ofNat 0)=c
    simp [integralStep]

theorem Phases.advance (ha : Phases h a) (hn : ∀ j, h (j+n)=h j) (i : ℤ) :
    (a (i+n)-a i)%3=(a n-a 0)%3 := by
  have ht (x : ℤ) :
      (a (x+1+n)-a (x+1))%3=(a (x+n)-a x)%3 := by
    have h₁ := ha x
    have h₂ := ha (x+n)
    rw [show x+n+1=x+1+n by ring,hn,hn] at h₂
    omega
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih => exact (ht i).trans ih
  | pred i ih =>
    have he := ht (-(i:ℤ)-1)
    rw [sub_add_cancel] at he
    exact he.symm.trans ih

theorem Phases.return_three (ha : Phases h a) (hn : ∀ j, h (j+n)=h j) (i : ℤ) :
    h (i+3*n)=h i ∧ a (i+3*n)%3=a i%3 := by
  rw [show i+3*n=i+n+n+n by ring]
  refine ⟨by rw [hn,hn,hn],?_⟩
  have := ha.advance hn i
  have := ha.advance hn (i+n)
  have := ha.advance hn (i+n+n)
  omega

theorem vertical {T : Set Pt} (h : DoublyPeriodic T) :
    ∃ n : ℤ, 0<n ∧ IsPeriod T (0,n) := by
  obtain ⟨u,v,hd,hu,hv⟩ := h
  have he : (-v.1) • u + u.1 • v = ((0:ℤ),det u v) := by
    ext <;> simp [zsmul_eq_mul,det] <;> ring
  have hh := (hu.mult (-v.1)).add (hv.mult u.1)
  rw [he] at hh
  rcases lt_or_gt_of_ne hd with h|h
  · exact ⟨_,neg_pos.mpr h,by simpa using hh.neg⟩
  · exact ⟨_,h,hh⟩

end Broadcast.Grid
