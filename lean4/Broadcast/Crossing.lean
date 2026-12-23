import Broadcast.Relations
/-! Nearest points on two strings of opposite slopes. The two
linear coordinates can be reduced independently modulo six. -/
namespace Broadcast.Grid

def level (b : Bool) (p : Pt) := p.1 + (if b then p.2 else -p.2)
def strand (b : Bool) (x l : ℤ) : Pt := (x,if b then l-x else x-l)

@[simp] theorem level_strand (b : Bool) (x l : ℤ) : level b (strand b x l) = l := by
  cases b <;> simp [level,strand]
@[simp] theorem strand_first (b : Bool) (x l : ℤ) : (strand b x l).1 = x := rfl
@[simp] theorem strand_level (b : Bool) (p : Pt) : strand b p.1 (level b p) = p := by
  cases b <;> simp [level,strand]
theorem strand_add (b : Bool) (x y l k : ℤ) :
    strand b (x+y) (l+k) = strand b x l + strand b y k := by
  cases b <;> simp [strand,Prod.ext_iff] <;> ring
theorem level_sub (b : Bool) (p q : Pt) : level b (q-p) = level b q - level b p := by
  cases b <;> simp [level] <;> ring

theorem line {P : Pt → Prop} {b : Bool} {a : ℤ}
    (step : ∀ p, P p → P (p+strand b a 0) ∧ P (p+strand b (-a) 0))
    {p : Pt} (h : P p) (i : ℤ) : P (p+strand b (i*a) 0) := by
  induction i using Int.induction_on with
  | zero =>
    have : strand b 0 0 = 0 := by cases b <;> rfl
    simpa [this]
  | succ j ih =>
    rw [add_mul,one_mul,show strand b (j*a+a) 0 =
      strand b (j*a) 0 + strand b a 0 by simp [← strand_add],← add_assoc]
    exact (step _ ih).1
  | pred j ih =>
    rw [sub_mul,one_mul,sub_eq_add_neg,show strand b (-(j:ℤ)*a+-a) 0 =
      strand b (-(j:ℤ)*a) 0 + strand b (-a) 0 by simp [← strand_add],← add_assoc]
    exact (step _ ih).2

theorem crossing (p q : Pt) :
    ∃ i j : ℤ, dist (p+strand true (i*3) 0) (q+strand false (j*3) 0) ≤ 3 := by
  refine ⟨(q.1-p.1-q.2+p.2+3)/6,(p.1-q.1+p.2-q.2+3)/6,?_⟩
  simp [dist,strand]
  omega

end Broadcast.Grid

namespace Broadcast.Packed
open Grid

def BothSteps (A : List ℕ) (R : List Bond) (b : Bool) :=
  A.all fun m => Forces R m (strand b 3 0) && Forces R m (strand b (-3) 0)

theorem opposite_lines {A B : List ℕ} {R : List Bond} {T : Set Pt}
    (ht : ∀ p ∈ T, Tracks medium T p R)
    (ha : BothSteps A R true=true) (hb : BothSteps B R false=true)
    (hs : Separated A B R=true) :
    (∀ p ∈ T, photo medium T p ∉ A) ∨ (∀ p ∈ T, photo medium T p ∉ B) := by
  have extend (D : List ℕ) (b : Bool) (hd : BothSteps D R b=true)
      (p) (hp : p ∈ T ∧ photo medium T p ∈ D) :
      (p+strand b 3 0 ∈ T ∧ photo medium T (p+strand b 3 0) ∈ D) ∧
      (p+strand b (-3) 0 ∈ T ∧ photo medium T (p+strand b (-3) 0) ∈ D) := by
    have hh := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hd _ hp.2)
    obtain ⟨h₁,h₂⟩ := forced_copy ht hp.1 hh.1
    obtain ⟨h₃,h₄⟩ := forced_copy ht hp.1 hh.2
    exact ⟨⟨h₁,h₂.symm ▸ hp.2⟩,h₃,h₄.symm ▸ hp.2⟩
  by_contra! h
  obtain ⟨⟨p,hp,h₁⟩,q,hq,h₂⟩ := h
  obtain ⟨i,j,hd⟩ := crossing p q
  have hh := line (P:=fun x => x ∈ T ∧ photo medium T x ∈ A) (extend A true ha) (p:=p) ⟨hp,h₁⟩ i
  have hx := line (P:=fun x => x ∈ T ∧ photo medium T x ∈ B) (extend B false hb) (p:=q) ⟨hq,h₂⟩ j
  exact (not_lt_of_ge (hd.trans (by decide : 3 ≤ 4))) (separated medium_ball hs hh.2 (ht _ hh.1)
    hx.1 hx.2)

end Broadcast.Packed
