import Broadcast.Slices
/-! Recovery from a strip of zeros, including the exceptional
diagonal direction. -/
open Finset
noncomputable section
namespace Broadcast.Raw
open Grid
variable {A B : ℤ} {k : ℕ} {p : Pt} {f : Image}

theorem equation (h : Null (k+1) f) (x : Pt) :
    ∑ v ∈ radius (k+1), (kernel (k+1) v:ℤ)*f (x+v) = 0 :=
  by simpa [sums] using h x

def slope (p : Pt) : ℤ := p.2 - p.1

theorem diag_recover (hk : 1 ≤ k) (hf : Small f) (h : Null (k+1) f)
    (hz : ∀ q, slope p - 2*k ≤ slope q → slope q < slope p → f q = 0) : f p = 0 := by
  have hs (i : ℕ) : slope (p+i • diag) = slope p := by simp [slope,diag]
  apply stop (k := k) hf p
  · intro i
    let x := p+i • diag - up k
    have he := face (k := k) (d := k) le_rfl (by omega) f x
    have hh : ∑ v ∈ layer k k, (kernel (k+1) v:ℤ)*f (x+v) = 0 := by
      rw [← equation h x]
      refine sum_subset (filter_subset _ _) ?_
      intro v hv hn
      simp only [layer,mem_filter,hv,true_and] at hn
      rw [rad] at hv
      have hl : slope (x+v) = slope p-k+(v.2-v.1) := by
        rw [← hs i]
        simp only [x,up,slope,Prod.snd_add,Prod.snd_sub,Prod.fst_add,Prod.fst_sub]
        ring
      rw [hz _ (by omega) (by omega),mul_zero]
    rw [he,show k+1-k = 1 by omega,Nat.cast_one,one_mul] at hh
    simpa [x] using hh
  · intro i
    let x := p+i • diag - up (↑(k-1:ℕ))
    have hd : Disjoint (layer k k) (layer k (k-1)) := by
      apply disjoint_left.mpr
      intro v hv hw
      simp only [layer,mem_filter] at hv hw
      omega
    have hh : ∑ v ∈ layer k k ∪ layer k (k-1), (kernel (k+1) v:ℤ)*f (x+v) = 0 := by
      rw [← equation h x]
      refine sum_subset (union_subset (filter_subset _ _) (filter_subset _ _)) ?_
      intro v hv hn
      simp only [mem_union,layer,mem_filter,hv,true_and] at hn
      rw [rad] at hv
      have hl : slope (x+v) = slope p-↑(k-1:ℕ)+(v.2-v.1) := by
        rw [← hs i]
        simp only [x,up,slope,Prod.snd_add,Prod.snd_sub,Prod.fst_add,Prod.fst_sub]
        ring
      rw [hz _ (by omega) (by omega),mul_zero]
    have he : x+up k = p+i • diag + up 1 := by
      ext <;> dsimp [x,up] <;> omega
    rw [sum_union hd,face le_rfl (by omega),face (by omega) (by omega),he,
      show k+1-k = 1 by omega,show k+1-(k-1) = 2 by omega,show k-1+1 = k by omega] at hh
    simpa [x] using hh

def ht (A B : ℤ) (p : Pt) : ℤ := A*p.2-B*p.1

theorem span (ha : B < A) (hb : 0 ≤ B) {v : Pt} (hv : v ∈ radius (k+1))
    (hne : v ≠ up k) : -A*k ≤ ht A B v ∧ ht A B v < A*k := by
  rw [rad] at hv
  have hpos : 0 < A := by omega
  have h₁ : -(k:ℤ)+v.1.natAbs ≤ v.2 := by omega
  have h₂ : v.2 ≤ (k:ℤ)-v.1.natAbs := by omega
  have h₃ := mul_le_mul_of_nonneg_left h₁ hpos.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ hpos.le
  have h₅ := mul_le_mul_of_nonneg_left (show -(v.1.natAbs:ℤ) ≤ v.1 by omega) hb
  have h₆ := mul_le_mul_of_nonneg_left (show v.1 ≤ v.1.natAbs by omega) hb
  unfold ht
  by_cases he : v.1 = 0
  · have hh : v.2 < (k:ℤ) := by simp [up,Prod.ext_iff,he] at hne; omega
    rw [he,mul_zero,sub_zero,neg_mul]
    exact ⟨by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by omega) hpos.le,
      mul_lt_mul_of_pos_left hh hpos⟩
  · have hm := mul_lt_mul_of_pos_right ha (show (0:ℤ) < v.1.natAbs by omega)
    constructor <;> linarith only [h₃,h₄,h₅,h₆,hm]

theorem recover (hk : 1 ≤ k) (ha : 0 < A) (hb : 0 ≤ B) (hab : B ≤ A)
    (hf : Small f) (h : Null (k+1) f)
    (hz : ∀ q, ht A B p - 2*A*k ≤ ht A B q → ht A B q < ht A B p → f q = 0) :
    f p = 0 := by
  rcases hab.eq_or_lt with rfl|hlt
  · refine diag_recover hk hf h (fun q h₁ h₂ => hz q ?_ ?_)
    · have := mul_le_mul_of_nonneg_left h₁ ha.le
      unfold slope at this
      unfold ht
      linarith only [this]
    · have := mul_lt_mul_of_pos_left h₂ ha
      unfold slope at this
      unfold ht
      linarith only [this]
  · have he := equation h (p-up k)
    have hm : up (k:ℤ) ∈ radius (k+1) := by rw [rad]; simp [up]
    rw [sum_eq_single_of_mem (up k) hm] at he
    · simpa [key,up] using he
    · intro v hv hn
      have hu := span hlt hb hv hn
      have hx : ht A B (p-up k+v) = ht A B p-A*k+ht A B v := by
        dsimp [ht,up]; ring
      rw [hz _ (by linarith only [hx,hu.1]) (by linarith only [hx,hu.2]),mul_zero]

end Broadcast.Raw
end
