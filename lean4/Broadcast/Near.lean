import Broadcast.Paths

/-! §9. Exclude all nearby offsets except for the three axial types.
No bound on k is used. -/
open Finset
noncomputable section
namespace Broadcast.Shell.Spec
open Grid
variable (a : Spec) {T : Set Pt} {p : Pt} {e : Dir} {b : Bool} {u v : ℕ}

theorem rates :
    a.tariff a.k (a.t-2) = a.r-2 ∧
    a.tariff (a.k-1) (a.t-2) = a.r ∧
    a.tariff (a.k-2) (a.t-2) = a.r ∧
    a.tariff (a.k-1) (a.t-1) = 2 ∧
    a.tariff (a.k-2) (a.t-1) = 2 ∧
    a.tariff (a.k-3) (a.t-1) = 2 := by
  have := a.range
  unfold tariff pair t
  repeat' apply And.intro
  all_goals split_ifs <;> omega

theorem last_four (h : 3 ≤ a.k) (T : Set Pt) (p : Pt) :
    a.income T p a.k + (a.income T p (a.k-1) + (a.income T p (a.k-2) +
      a.income T p (a.k-3))) ≤ a.credit T p := by
  have ha := a.via_shells {a.k,a.k-1,a.k-2,a.k-3} T p
  rwa [sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_singleton]; omega),sum_singleton] at ha

theorem last_three (T : Set Pt) (p : Pt) :
    a.income T p a.k + (a.income T p (a.k-1) + a.income T p (a.k-2)) ≤ a.credit T p := by
  have h := a.k_ge
  have ha := a.via_shells {a.k,a.k-1,a.k-2} T p
  rwa [sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_singleton]; omega),sum_singleton] at ha

theorem near_strict (h : Towards T p e b u v) (hd : u+v ≤ a.D-3) :
    8 < a.credit T p := by
  obtain ⟨he,h₁,h₂,_,_,h₃⟩ := a.rates
  have hr := a.range
  have ht : a.t = a.k+a.r-1 := rfl
  unfold D at hd
  have m := a.path_one (j := a.k) (l := a.t-2) h (by omega) (by omega)
  have n := a.path_one (j := a.k-1) (l := a.t-2) h (by omega) (by omega)
  have o := a.path_one (j := a.k-2) (l := a.t-2) h (by omega) (by omega)
  rcases hr with hr|hr
  · have q := a.path_one (j := a.k-3) (l := a.t-1) h (by omega) (by omega)
    have := a.last_four hr.2 T p
    omega
  · have := a.last_three T p
    omega

theorem near_nonaxis (h : Towards T p e b u v) (hd : u+v = a.D-2) (hv : 1 ≤ v) :
    8 < a.credit T p := by
  obtain ⟨he,h₁,_,_,h₂,_⟩ := a.rates
  have hr := a.range
  have ht : a.t = a.k+a.r-1 := rfl
  unfold D at hd
  have m := a.path_many (m := 1) (j := a.k) (l := a.t-2) h hv (by omega) (by omega) (by omega)
  have n := a.path_many (m := 1) (j := a.k-1) (l := a.t-2) h hv (by omega) (by omega) (by omega)
  have o := a.path_one (j := a.k-2) (l := a.t-1) h (by omega) (by omega)
  have := a.last_three T p
  omega

theorem near_transverse (h : Towards T p e b u v) (hd : u+v = a.D-1) (hv : 2 ≤ v) :
    8 < a.credit T p := by
  obtain ⟨he,_,_,h₁,_,_⟩ := a.rates
  have hr := a.range
  have ht : a.t = a.k+a.r-1 := rfl
  unfold D at hd
  have m := a.path_many (m := 2) (j := a.k) (l := a.t-2) h hv (by omega) (by omega) (by omega)
  have := a.last_three T p
  rcases hr with hr|hr
  · have n := a.path_many (m := 2) (j := a.k-1) (l := a.t-1) h hv (by omega) (by omega) (by omega)
    omega
  · have n := a.path_many (m := 1) (j := a.k-1) (l := a.t-1) h (by omega) (by omega) (by omega) (by omega)
    omega

def A (p : Pt) (e : Dir) := ax p e ((a.D:ℤ)-1)
def B (p : Pt) (e : Dir) (b : Bool) := loc p e b ((a.D:ℤ)-2) 1
def C (p : Pt) (e : Dir) := ax p e ((a.D:ℤ)-2)

def Low (T : Set Pt) (p : Pt) := p ∈ T ∧ a.credit T p ≤ 8
def Weak (T : Set Pt) (p : Pt) := p ∈ T ∧ a.credit T p < 8

theorem near_classify (hp : a.Low T p) {q : Pt} (hq : q ∈ T)
    (hn : p ≠ q) (hd : Grid.dist q p < a.D) :
    ∃ e, q = a.A p e ∨ q = a.C p e ∨ ∃ b, q = a.B p e b := by
  obtain ⟨e,b,u,v,hv,rfl⟩ := normalize p q
  have h : Towards T p e b u v := ⟨hp.1,hq,hn,hv⟩
  rw [loc_norm] at hd
  have h₀ := a.D_ge
  have h₁ := hp.2
  have h₂ : a.D-2 ≤ u+v := by
    by_contra! hh
    exact (a.near_strict h (by omega)).not_ge h₁
  refine ⟨e,?_⟩
  by_cases hm : u+v = a.D-2
  · have hx : v = 0 := by
      by_contra hh
      exact (a.near_nonaxis h hm (by omega)).not_ge h₁
    exact Or.inr (Or.inl (by rw [hx]; simp [C,show (u:ℤ) = (a.D:ℤ)-2 by omega]))
  have hl : v < 2 := by
    by_contra! hh
    exact (a.near_transverse h (by omega) hh).not_ge h₁
  rcases (show v = 0 ∨ v = 1 by omega) with h0|h0
  · exact Or.inl (by rw [h0]; simp [A,show (u:ℤ) = (a.D:ℤ)-1 by omega])
  · exact Or.inr (Or.inr ⟨b,by rw [h0]; simp [B,show (u:ℤ) = (a.D:ℤ)-2 by omega]⟩)

end Broadcast.Shell.Spec
end
