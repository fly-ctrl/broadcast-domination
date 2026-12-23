import Broadcast.Separation

/-! §6. Test on either axis. The transverse coordinate is not reflected. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Long

def move (i : Bool) (k : ℤ) (p : P) : P :=
  if i then (p.1,p.2+k) else (p.1+k,p.2)

@[simp] theorem axis_move (i : Bool) (k : ℤ) (p : P) :
    axis i (move i k p) = axis i p + k := by cases i <;> rfl

@[simp] theorem cross_move (i : Bool) (k : ℤ) (p : P) :
    axis (!i) (move i k p) = axis (!i) p := by cases i <;> rfl

theorem valid_move {p : P} (hp : valid p) {k : ℤ} (hk : k%2 = 0) (i : Bool) :
    valid (move i k p) := by
  unfold valid at *
  cases i <;> simp [move] <;> omega

theorem sum_single_cap {S : Finset P} {f : P → ℤ} {M : ℤ} (hm : 0 ≤ M)
    (cap : ∀ q ∈ S, 0 < f q → f q ≤ M)
    (one : ∀ q ∈ S, 0 < f q → ∀ s ∈ S, 0 < f s → q = s) : ∑ q ∈ S, f q ≤ M := by
  by_cases h : ∃ q ∈ S, 0 < f q
  · obtain ⟨q,hq,hq'⟩ := h
    rw [← add_sum_erase S f hq]
    refine add_le_of_le_of_nonpos (cap q hq hq') (sum_nonpos ?_)
    intro s hs
    obtain ⟨hne,hs⟩ := mem_erase.mp hs
    exact le_of_not_gt fun hh => hne (one q hq hq' s hs hh).symm
  · push Not at h
    exact (sum_nonpos h).trans hm

namespace Params
variable (a : Params)
def meet (x y : ℤ) := y-a.D/2 ≤ x ∧ x < y+(a.D+1)/2
def miss (b : Bool) (x y : ℤ) :=
  if b then x < y-a.D/2 else y+(a.D+1)/2 ≤ x

def Near (S : Finset P) (p q : P) := q ∈ S ∧ close a.W p q

def Witness (S : Finset P) (p : P) (i b : Bool) (q : P) :=
  a.Near S p q ∧ a.miss b (axis i p) (axis i q) ∧ a.meet (axis (!i) p) (axis (!i) q)

theorem meet_core {p q : P} (hp : valid p) {i : Bool}
    (h₁ : a.meet (axis i p) (axis i q)) (h₂ : a.meet (axis (!i) p) (axis (!i) q)) :
    p ∈ core a.D q := by
  cases i
  · exact mem_core.mpr ⟨h₁,h₂,hp⟩
  · exact mem_core.mpr ⟨h₂,h₁,hp⟩

theorem nearby {p x q : P} {S : Finset P} (hq : q ∈ S)
    (hx : close (27*a.r/2) x p) (h : 0 < a.sig x q) : a.Near S p q := by
  have ht := a.he
  have h' := a.sig_pos.mp h
  refine ⟨hq,?_⟩
  rw [close_iff] at h' hx ⊢
  unfold W
  omega

def Offset (b : Bool) (k : ℤ) :=
  2*|k| ≤ 27*a.r ∧ k%2 = 0 ∧ (if b then a.r ≤ 2*k else a.r ≤ -2*k)

theorem move_close {b : Bool} {k : ℤ} (ho : a.Offset b k) (i : Bool) (p : P) :
    close (27*a.r/2) (move i k p) p := by
  apply axes_close (i := i)
  · rw [axis_move,add_sub_cancel_left]
    have := ho.1
    omega
  · rw [cross_move,sub_self,abs_zero]
    have := a.hr
    omega

theorem transverse {S : Finset P} {p q : P} {i b : Bool} {k : ℤ}
    (hp : valid p) (hz : a.Hole S p) (hw : ¬ ∃ z, a.Witness S p i b z)
    (ho : a.Offset b k) (hq : q ∈ S) (hs : 0 < a.sig (move i k p) q) :
    ¬ a.meet (axis (!i) p) (axis (!i) q) := by
  intro h
  have hm : ¬ a.meet (axis i p) (axis i q) := fun hh => hz _ hq (a.meet_core hp hh h)
  have hx := close_axis (a.sig_pos.mp hs) i
  rw [axis_move,abs_le] at hx
  apply hw
  refine ⟨q, a.nearby hq (a.move_close ho i p) hs, ?_,h⟩
  have := a.he
  have hb := ho.2.2
  unfold meet at hm
  cases b <;> simp [miss] at hb ⊢ <;> omega

def Double (S : Finset P) (p : P) (i j : Bool) (k : ℤ) :=
  ∃ q ∈ S, ∃ z ∈ S, q ≠ z ∧
    0 < a.sig (move i k p) q ∧ 0 < a.sig (move i k p) z ∧
    a.miss j (axis (!i) p) (axis (!i) q) ∧ a.miss j (axis (!i) p) (axis (!i) z)

theorem need_double {S : Finset P} {p : P} {i b : Bool} {k : ℤ}
    (hp : valid p) (hz : a.Hole S p) (ht : a.Tested S p)
    (hw : ¬ ∃ z, a.Witness S p i b z) (ho : a.Offset b k) :
    a.Double S p i false k ∨ a.Double S p i true k := by
  let x := move i k p
  let f := fun q => a.miss true (axis (!i) p) (axis (!i) q)
  have hr := a.hr
  have he := a.he
  have hs : a.Supply S x := by
    apply ht x (valid_move hp ho.2.1 i)
    have := a.move_close ho i p
    rw [close_iff] at this ⊢
    dsimp [x]
    omega
  unfold Supply at hs
  by_contra! hn
  have h₁ : ∑ q ∈ S.filter f, a.sig x q ≤ (a.r-1)/2 := by
    apply sum_single_cap (by omega)
    · intro q hq h
      have hm := (mem_filter.mp hq).2
      dsimp [x]
      have hu := a.sig_axis (move i k p) q (!i)
      rw [cross_move,abs_eq_max_neg] at hu
      simp [f,miss] at hm
      omega
    · intro q hq h z hz' h'
      by_contra hne
      exact hn.2 ⟨q,(mem_filter.mp hq).1,z,(mem_filter.mp hz').1,hne,h,h',
        (mem_filter.mp hq).2,(mem_filter.mp hz').2⟩
  have hm : ∀ q ∈ S.filter (fun q => ¬ f q), 0 < a.sig x q →
      a.miss false (axis (!i) p) (axis (!i) q) := by
    intro q hq hs'
    obtain ⟨hq,hf⟩ := mem_filter.mp hq
    have hh := a.transverse hp hz hw ho hq hs'
    simp [f,miss,meet] at hf hh ⊢
    omega
  have h₂ : ∑ q ∈ S.filter (fun q => ¬ f q), a.sig x q ≤ a.r/2 := by
    apply sum_single_cap (by omega)
    · intro q hq h
      have hq' := hm _ hq h
      simp [miss] at hq'
      have hu := a.sig_axis (move i k p) q (!i)
      rw [cross_move,abs_eq_max_neg] at hu
      dsimp [x]
      omega
    · intro q hq h z hz' h'
      by_contra hne
      exact hn.1 ⟨q,(mem_filter.mp hq).1,z,(mem_filter.mp hz').1,hne,h,h',hm _ hq h,hm _ hz' h'⟩
  have hadd := add_le_add h₁ h₂
  rw [sum_filter_add_sum_filter_not] at hadd
  exact (show (a.r-1)/2+a.r/2 < a.r by omega).not_ge (hs.trans hadd)

end Params
end Broadcast.Long
end
