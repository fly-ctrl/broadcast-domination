import Broadcast.CornerSteps
import Broadcast.Translate
/-! The rigidity part of §7 uses only a separation inequality and
the two incident edges at each corner, in common real uv coordinates. -/
open Broadcast.Long
noncomputable section
namespace Broadcast.Plane

structure Widths (r F a b : ℝ) : Prop where
  size : |a|+|b| ≤ r
  prod : a*b=F

def Incident (T : Set Pt) (p : Pt) (D a b : ℝ) (i j : Bool) :=
  p+orient i (D,b) ∈ T ∧ p+orient j (-a,D) ∈ T

structure CornerNet (T : Set Pt) (D r F d : ℝ) : Prop where
  fp : 0 < F
  dp : 0 < D
  gap : 2*r < d
  margin : D+r < 2*d
  apart : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → d ≤ boxDist p q
  edges : ∀ p ∈ T, ∀ i j, ∃ a b, Widths r F a b ∧ Incident T p D a b i j

variable {T : Set Pt} {D r F d a b a' b' : ℝ} {p : Pt}

theorem Widths.left (h : Widths r F a b) : |a| ≤ r := by
  linarith only [h.size,abs_nonneg b]
theorem Widths.right (h : Widths r F a b) : |b| ≤ r := by
  linarith only [h.size,abs_nonneg a]

namespace CornerNet
variable (h : CornerNet T D r F d)
include h

theorem hor (hv : Widths r F a b) (hw : Widths r F a' b') {i : Bool}
    (hx : p+orient i (D,b) ∈ T) (hy : p+orient i (D,b') ∈ T) :
    a=a' ∧ b=b' := by
  have hh : b=b' := by
    by_contra hn
    have hu : p+orient i (D,b) ≠ p+orient i (D,b') := by cases i <;> simp [orient,hn]
    have hd := h.apart _ hx _ hy hu
    have hb := abs_le.mp hv.right
    have hb' := abs_le.mp hw.right
    have he : boxDist (p+orient i (D,b)) (p+orient i (D,b')) ≤ 2*r := by
      rw [boxDist_le]
      cases i <;> simp [orient] <;> (repeat' apply And.intro) <;> linarith
    exact h.gap.not_ge (hd.trans he)
  subst b'
  exact ⟨mul_right_cancel₀ (right_ne_zero_of_mul (hv.prod.trans_ne h.fp.ne'))
    (hv.prod.trans hw.prod.symm),rfl⟩

theorem vert (hv : Widths r F a b) (hw : Widths r F a' b') {j : Bool}
    (hx : p+orient j (-a,D) ∈ T) (hy : p+orient j (-a',D) ∈ T) :
    a=a' ∧ b=b' := by
  have hh : a=a' := by
    by_contra hn
    have hu : p+orient j (-a,D) ≠ p+orient j (-a',D) := by cases j <;> simp [orient,hn]
    have hd := h.apart _ hx _ hy hu
    have hb := abs_le.mp hv.left
    have hb' := abs_le.mp hw.left
    have he : boxDist (p+orient j (-a,D)) (p+orient j (-a',D)) ≤ 2*r := by
      rw [boxDist_le]
      cases j <;> simp [orient] <;> (repeat' apply And.intro) <;> linarith
    exact h.gap.not_ge (hd.trans he)
  subst a'
  exact ⟨rfl,mul_left_cancel₀ (left_ne_zero_of_mul (hv.prod.trans_ne h.fp.ne'))
    (hv.prod.trans hw.prod.symm)⟩

def Around (T : Set Pt) (D a b : ℝ) (p : Pt) :=
  p ∈ T ∧ ∀ i j, Incident T p D a b i j

theorem around (hp : p ∈ T) (hw : Widths r F a b) {i j : Bool}
    (he : Incident T p D a b i j) : Around T D a b p := by
  refine ⟨hp,fun k l => ?_⟩
  obtain ⟨x,y,hv,hz⟩ := h.edges p hp i l
  obtain ⟨rfl,rfl⟩ := h.hor hw hv he.1 hz.1
  obtain ⟨x,y,hv,hg⟩ := h.edges p hp k l
  obtain ⟨rfl,rfl⟩ := h.vert hw hv hz.2 hg.2
  exact hg

omit h in
theorem back (x : Pt) (i : Bool) : p+orient i x+orient (!i) x=p := by
  cases i <;> simp [orient]

theorem extend_h (hw : Widths r F a b) (hp : Around T D a b p) (i : Bool) :
    Around T D a b (p+orient i (D,b)) := by
  have hq := (hp.2 i false).1
  have hz : p+orient i (D,b)+orient (!i) (D,b) ∈ T := by rw [back]; exact hp.1
  obtain ⟨x,y,hv,hg⟩ := h.edges _ hq (!i) false
  obtain ⟨rfl,rfl⟩ := h.hor hw hv hz hg.1
  exact h.around hq hw hg

theorem extend_v (hw : Widths r F a b) (hp : Around T D a b p) (i : Bool) :
    Around T D a b (p+orient i (-a,D)) := by
  have hq := (hp.2 false i).2
  have hz : p+orient i (-a,D)+orient (!i) (-a,D) ∈ T := by rw [back]; exact hp.1
  obtain ⟨x,y,hv,hg⟩ := h.edges _ hq false (!i)
  obtain ⟨rfl,rfl⟩ := h.vert hw hv hz hg.2
  exact h.around hq hw hg

omit h in
theorem extend {P : Pt → Prop} (v : Pt) (hp : P p)
    (he : ∀ x, P x → ∀ i, P (x+orient i v)) (n : ℤ) : P (p+n • v) := by
  induction n using Int.induction_on with
  | zero => simpa using hp
  | succ n ih => rw [add_smul,one_smul,← add_assoc]; exact he _ ih false
  | pred n ih => rw [sub_smul,one_smul,sub_eq_add_neg,← add_assoc]; exact he _ ih true

theorem contains (hw : Widths r F a b) (hp : Around T D a b p) :
    shift p (lattice (D,b) (-a,D)) ⊆ T := by
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨i,j,rfl⟩ := mem_lattice.mp hq
  have hh := extend (D,b) hp (fun _ => h.extend_h hw) i
  have hv := extend (-a,D) hh (fun _ => h.extend_v hw) j
  convert hv.1 using 1
  ext <;> simp [zsmul_eq_mul] <;> ring

end CornerNet
end Broadcast.Plane
end
