import Broadcast.Extreme
import Mathlib.Tactic.LinearCombination

/-! The values in one finite-width band determine the whole array.
If there is a period parallel to the band, only finitely many band
states are possible. -/
open Finset
noncomputable section
namespace Broadcast.Raw
open Grid
variable {A B : ℤ} {k t : ℕ} {f : Image}

theorem Null.move (h : Null t f) (u : Pt) : Null t (fun p => f (p+u)) := by
  intro x
  simp only [sums,add_right_comm x _ u]
  exact h (x+u)

theorem Null.change (h : Null t f) {g : Pt → Pt} (hi : Function.Bijective g)
    (ha : ∀ u v, g (u+v) = g u+g v) (hd : ∀ u, Grid.dist (g u) 0 = Grid.dist u 0) :
    Null t (fun p => f (g p)) := by
  have hs (u : Pt) : g u ∈ radius t ↔ u ∈ radius t := by simp [radius,hd]
  have hp (u : Pt) : kernel t (g u) = kernel t u := by
    have he (z : Pt) : kernel t z = t-Grid.dist z 0 := by simp [kernel,power,Grid.dist]
    rw [he,hd,he]
  intro x
  apply Eq.trans _ (h (g x))
  unfold sums
  apply sum_bij (fun u _ => g u)
  · exact fun u hu => (hs u).mpr hu
  · exact fun _ _ _ _ he => hi.1 he
  · intro v hv
    obtain ⟨u,rfl⟩ := hi.2 v
    exact ⟨u,(hs _).mp hv,rfl⟩
  · intro u _; simp [ha,hp]

theorem grow (hk : 1 ≤ k) (ha : 0 < A) (hb : 0 ≤ B) (hab : B ≤ A)
    (hf : Small f) (h : Null (k+1) f)
    (hz : ∀ p, 0 ≤ ht A B p → ht A B p ≤ 2*A*k → f p = 0) :
    ∀ p, 0 ≤ ht A B p → f p = 0 := by
  have hh (n : ℕ) : ∀ p, 0 ≤ ht A B p → ht A B p ≤ n → f p = 0 := by
    induction n with
    | zero =>
      intro p hp hp'
      exact hz p hp (hp'.trans (by simp; positivity))
    | succ n ih =>
      intro p hp hp'
      by_cases he : ht A B p ≤ 2*A*k
      · exact hz p hp he
      apply recover hk ha hb hab hf h
      exact fun q hq hq' => ih q (by omega) (by omega)
  intro p hp
  exact hh (ht A B p).toNat p hp (by omega)

theorem vanish (hk : 1 ≤ k) (ha : 0 < A) (hb : 0 ≤ B) (hab : B ≤ A)
    (hf : Small f) (h : Null (k+1) f)
    (hz : ∀ p, -(2*A*k) ≤ ht A B p → ht A B p ≤ 2*A*k → f p = 0) : ∀ p, f p = 0 := by
  have hw : 0 ≤ 2*A*(k:ℤ) := by positivity
  intro p
  rcases le_total 0 (ht A B p) with he|he
  · exact grow hk ha hb hab hf h (fun q hq hh => hz q (by omega) hh) p he
  · have ht' (q : Pt) : ht A B (-q) = -ht A B q := by simp [ht]; ring
    have h' := h.change (g := Neg.neg) (Equiv.neg Pt).bijective (fun _ _ => neg_add _ _)
      (by intro q; simp [Grid.dist])
    have hf' : Small (fun q => f (-q)) := by
      obtain ⟨C,hC⟩ := hf; exact ⟨C,fun q => hC _⟩
    have hy := grow hk ha hb hab hf' h' (by
      intro q hq hq'
      exact hz (-q) (by rw [ht']; omega) (by rw [ht']; omega)) (-p) (by rw [ht']; omega)
    simpa using hy

def Slab (A B W : ℤ) := {q : Pt // 0 ≤ q.1 ∧ q.1 < A ∧ -W ≤ ht A B q ∧ ht A B q ≤ W}

theorem slab_finite (ha : 0 < A) (B W : ℤ) : Finite (Slab A B W) := by
  let tag : Slab A B W → (Set.Ico 0 A) × (Set.Icc (-W) W) := fun q =>
    (⟨q.val.1,q.property.1,q.property.2.1⟩,⟨ht A B q.val,q.property.2.2⟩)
  refine Finite.of_injective tag ?_
  intro u v he
  have hx : u.val.1 = v.val.1 := congrArg (fun z => z.1.val) he
  have hh : ht A B u.val = ht A B v.val := congrArg (fun z => z.2.val) he
  rw [ht,ht,hx,sub_left_inj] at hh
  exact Subtype.ext (Prod.ext hx (mul_left_cancel₀ ha.ne' hh))

theorem band_repeat (ha : 0 < A) (hf : Small f) (h : Along f (A,B)) (W : ℤ) :
    ∃ i j : ℤ, i ≠ j ∧ ∀ q, -W ≤ ht A B q → ht A B q ≤ W →
      f (q+up i) = f (q+up j) := by
  obtain ⟨C,hC⟩ := hf
  let _ := slab_finite ha B W
  let state (i : ℤ) (q : Slab A B W) : Set.Icc (-(C:ℤ)) (C:ℤ) :=
    ⟨f (q.val+up i), by have := hC (q.val+up i); rw [Set.mem_Icc]; omega⟩
  obtain ⟨i,j,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite state
  refine ⟨i,j,hn,?_⟩
  intro q hq hq'
  let a := -(q.1/A)
  let u := q + a • (A,B)
  have hu : u.1 = q.1%A := by
    have hh := Int.emod_add_mul_ediv q.1 A
    dsimp [u,a]
    linear_combination -hh
  have hv : ht A B u = ht A B q := by
    simp [ht,u]; ring
  let v : Slab A B W := ⟨u,by rw [hu,hv]; exact
    ⟨Int.emod_nonneg _ ha.ne',Int.emod_lt_of_pos _ ha,hq,hq'⟩⟩
  have hh : f (u+up i) = f (u+up j) := congrArg Subtype.val (congrFun he v)
  unfold u at hh
  rw [add_right_comm q _ (up i),add_right_comm q _ (up j),h.zsmul a,h.zsmul a] at hh
  exact hh

end Broadcast.Raw
end
