import Broadcast.Major

/-! §10. In a direction without an occupied close offset the two
outer tests and their predecessors see no positive close supplier. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Shell
open Grid

theorem transverse {d e : Dir} (h : d ≠ e) (p : Pt) (b c : Bool) (x y u v : ℤ) :
    x-y.natAbs+u-v.natAbs ≤ (Grid.dist (loc p d b x y) (loc p e c u v) : ℤ) := by
  rcases d with ⟨i,s⟩
  rcases e with ⟨j,t⟩
  have ha : -(y.natAbs:ℤ) ≤ sg b y ∧ sg b y ≤ y.natAbs := by unfold sg; split <;> omega
  have hb : -(v.natAbs:ℤ) ≤ sg c v ∧ sg c v ≤ v.natAbs := by unfold sg; split <;> omega
  cases i <;> cases j <;> cases s <;> cases t <;>
    simp only [ne_eq,Prod.mk.injEq,true_and,false_and,not_true_eq_false,
      Bool.true_eq_false,Bool.false_eq_true] at h
  all_goals simp only [loc,Grid.dist,if_true,if_false,Bool.false_eq_true]
  all_goals simp only [show ∀ z, sg true z = z by simp [sg],
    show ∀ z, sg false z = -z by simp [sg]]; omega

namespace Spec
variable (a : Spec)

def Quiet (T : Set Pt) (p x : Pt) :=
  ∀ q ∈ T, p ≠ q → Grid.dist x q < a.t → a.D ≤ Grid.dist q p

def OnlyA (T : Set Pt) (p : Pt) := ∀ e, ¬ a.Major T p e

theorem clear {T : Set Pt} {p : Pt} (hp : a.Low T p) (hk : 3 ≤ a.k ∨ a.OnlyA T p)
    {d : Dir} (hd : ¬ a.Hit T p d) (b : Bool) {x y : ℤ}
    (h : (a.k:ℤ)-2 ≤ x-y.natAbs) : a.Quiet T p (loc p d b x y) := by
  intro q hq hn ht
  have hr := a.range
  have he : a.D = 2*a.k+a.r-2 := rfl
  have ht' : a.t = a.k+a.r-1 := rfl
  by_contra! hq'
  obtain ⟨e,h|h|⟨c,h⟩⟩ := a.near_classify hp hq hn hq'
  · have hh : a.A p e ∈ T := h ▸ hq
    have hde : d ≠ e := fun he => hd (he ▸ Or.inl hh)
    have hs := transverse hde p b true x y ((a.D:ℤ)-1) 0
    rw [h,A,ax] at ht
    omega
  · have hh : a.Major T p e := Or.inl (h ▸ hq)
    have hde : d ≠ e := fun he => hd (he ▸ Or.inr hh)
    have hs := transverse hde p b true x y ((a.D:ℤ)-2) 0
    have : 3 ≤ a.k := hk.resolve_right (fun h0 => h0 e hh)
    rw [h,C,ax] at ht
    omega
  · have hh : a.Major T p e := Or.inr ⟨c,h ▸ hq⟩
    have hde : d ≠ e := fun he => hd (he ▸ Or.inr hh)
    have hs := transverse hde p b c x y ((a.D:ℤ)-2) 1
    have : 3 ≤ a.k := hk.resolve_right (fun h0 => h0 e hh)
    rw [h,B] at ht
    omega

theorem weak_cases {T : Set Pt} {p : Pt} (hp : a.Weak T p) :
    3 ≤ a.k ∨ a.OnlyA T p := by
  have hr := a.range
  by_cases hk : 3 ≤ a.k
  · exact Or.inl hk
  right
  intro e h
  have := a.major_pays hp.1 h
  have := hp.2
  omega

end Spec
end Broadcast.Shell
end
