import Broadcast.Packing

/-! Periodic mass transport on the infinite grid. A common period
need not exceed the interaction radius. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid

def Agree (T : Set Pt) (p q : Pt) := ∀ d : Pt, p+d ∈ T ↔ q+d ∈ T

theorem Agree.mem {T : Set Pt} {p q : Pt} (h : Agree T p q) : p ∈ T ↔ q ∈ T := by
  simpa using h 0

theorem Agree.shift {T : Set Pt} {p q : Pt} (h : Agree T p q) (e : Pt) :
    Agree T (p+e) (q+e) := by
  intro d
  simpa [add_assoc] using h (e+d)

theorem dist_shift (p x y : Pt) : dist (p+x) (p+y) = dist x y := by
  simp [dist]

theorem dist_offset (p x : Pt) : dist (p+x) p = dist x 0 := by
  simpa using dist_shift p x 0

theorem offset_sum (k : ℕ) (p : Pt) (f : Pt → ℕ) :
    ∑ x ∈ diamond p k, f x = ∑ d ∈ diamond 0 k, f (p+d) := by
  symm
  apply sum_bij' (fun d _ => p+d) (fun x _ => x-p)
  · intro d hd; simpa [dist_offset] using hd
  · intro x hx; simpa [dist] using hx
  · intros; abel
  · intros; abel
  · intros; rfl

theorem neg_sum (k : ℕ) (f : Pt → ℕ) :
    ∑ x ∈ diamond 0 k, f (-x) = ∑ x ∈ diamond 0 k, f x := by
  refine sum_bij' (fun x _ => -x) (fun x _ => -x) ?_ ?_ ?_ ?_ ?_
  · intro d hd; simpa [dist] using hd
  · intro d hd; simpa [dist] using hd
  · intros; simp
  · intros; simp
  · intros; rfl

theorem transport {n : ℕ} {T : Set Pt} (hn : 0 < n) (ht : Repeats n T) (k : ℕ)
    (F : Pt → Pt → ℕ) (h : ∀ p q, Agree T p q → ∀ d, F p (p+d) = F q (q+d)) :
    ∑ p ∈ box n, ∑ q ∈ diamond p k, F p q =
    ∑ q ∈ box n, ∑ p ∈ diamond q k, F p q := by
  conv_lhs => arg 2; ext p; rw [offset_sum k p]
  conv_rhs => arg 2; ext q; rw [offset_sum k q]
  rw [sum_comm,sum_comm (s := box n) (t := diamond 0 k),← neg_sum k (fun d => ∑ p ∈ box n, F (p+d) p)]
  apply sum_congr rfl
  intro d _
  have hs := sum_shift hn (fun p => F p (p+d)) (fun p => h _ _ (repeats_add ht p) d) (-d)
  simpa using hs.symm

theorem agree_card {T : Set Pt} {p q : Pt} (h : Agree T p q)
    (k : ℕ) (P : Pt → Prop) [DecidablePred P]
    (hP : ∀ x y, Agree T x y → (P x ↔ P y)) :
    ((diamond p k).filter P).card = ((diamond q k).filter P).card := by
  rw [card_filter, card_filter, offset_sum k p, offset_sum k q]
  apply sum_congr rfl
  intro d _
  rw [if_congr (hP _ _ (h.shift d)) rfl rfl]

theorem tower_const (n m : ℕ) (T : Set Pt) :
    ∑ p ∈ box n, (if p ∈ T then m else 0) = (sites T n).card * m := by
  rw [← sum_filter,sum_const_nat (m := m) (fun _ _ => rfl)]
  rfl

theorem eq_of_pointwise {n : ℕ} {T : Set Pt} (hn : 0 < n) (ht : Repeats n T)
    (f g : Pt → ℕ) (h : ∀ p, f p ≤ g p)
    (hf : ∀ p q, Agree T p q → f p = f q)
    (hg : ∀ p q, Agree T p q → g p = g q)
    (he : ∑ p ∈ box n, f p = ∑ p ∈ box n, g p) (p : Pt) : f p = g p := by
  have hw : Agree T (wrap n p) p := repeats_add ht _
  rw [← hf _ _ hw,← hg _ _ hw]
  by_contra hne
  exact (sum_lt_sum (fun q _ => h q) ⟨_,wrap_mem hn p,lt_of_le_of_ne (h _) hne⟩).ne he

end Broadcast.Grid
end
