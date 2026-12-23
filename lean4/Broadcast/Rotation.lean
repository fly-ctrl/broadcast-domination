import Broadcast.Quadrant

/-! The four occupied quadrants must cycle. The short and long
coordinates differ by r-2. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Shell
open Grid

def turn (q : Pt) : Pt := (-q.2,q.1)
def Cross (T : Set Pt) (p q : Pt) :=
  p+q ∈ T ∧ p-q ∈ T ∧ p+turn q ∈ T ∧ p-turn q ∈ T

namespace Spec
variable (a : Spec) {T : Set Pt} {p : Pt}

def long : ℤ := (a.D:ℤ)-a.k
def step (b : Bool) : Pt := if b then (a.long,a.k) else (a.k,a.long)

theorem cross (hf : a.Perfect T) (hc : Covers a.t a.r T) (hp : p ∈ T) :
    ∃ b, Cross T p (a.step b) := by
  obtain ⟨x₁,y₁,hx₁,hy₁,hd₁,h₁⟩ := a.quadrant hf hc hp (false,true) true
  obtain ⟨x₂,y₂,hx₂,hy₂,hd₂,h₂⟩ := a.quadrant hf hc hp (false,false) true
  obtain ⟨x₃,y₃,hx₃,hy₃,hd₃,h₃⟩ := a.quadrant hf hc hp (false,false) false
  obtain ⟨x₄,y₄,hx₄,hy₄,hd₄,h₄⟩ := a.quadrant hf hc hp (false,true) false
  have w₁ : ¬ ((a.k:ℤ) < x₁ ∧ (a.k:ℤ) < x₄) :=
    fun h => a.no_two hf hc hp h.1 hy₁ hd₁ h₁ h.2 hy₄ hd₄ h₄
  have w₂ : ¬ ((a.k:ℤ) < x₂ ∧ (a.k:ℤ) < x₃) :=
    fun h => a.no_two hf hc hp h.1 hy₂ hd₂ h₂ h.2 hy₃ hd₃ h₃
  have w₃ : ¬ ((a.k:ℤ) < y₁ ∧ (a.k:ℤ) < y₂) := by
    intro h
    exact a.no_two hf hc hp (e := (true,true)) h.1 hx₁ (by omega)
      (show loc p (true,true) true y₁ x₁ ∈ T from h₁) h.2 hx₂ (by omega) h₂
  have w₄ : ¬ ((a.k:ℤ) < y₄ ∧ (a.k:ℤ) < y₃) := by
    intro h
    exact a.no_two hf hc hp (e := (true,false)) h.1 hx₄ (by omega)
      (show loc p (true,false) true y₄ x₄ ∈ T from h₄) h.2 hx₃ (by omega) h₃
  have hr := a.range
  have hd : a.D = 2*a.k+a.r-2 := rfl
  have cycle : ((x₁ = a.long ∧ y₁ = a.k) ∧ (x₂ = a.k ∧ y₂ = a.long) ∧
      (x₃ = a.long ∧ y₃ = a.k) ∧ (x₄ = a.k ∧ y₄ = a.long)) ∨
      ((x₁ = a.k ∧ y₁ = a.long) ∧ (x₂ = a.long ∧ y₂ = a.k) ∧
      (x₃ = a.k ∧ y₃ = a.long) ∧ (x₄ = a.long ∧ y₄ = a.k)) := by
    unfold long
    by_cases hx : x₁ = a.k
    · right; repeat' apply And.intro
      all_goals omega
    · left; repeat' apply And.intro
      all_goals omega
  obtain ⟨px,py⟩ := p
  rcases cycle with ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩|⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩
  · refine ⟨true,?_⟩
    simpa [Cross,step,turn,sub_eq_add_neg,loc,sg,Prod.mk_add_mk] using And.intro h₁ (And.intro h₃ (And.intro h₂ h₄))
  · refine ⟨false,?_⟩
    simpa [Cross,step,turn,sub_eq_add_neg,loc,sg,Prod.mk_add_mk] using And.intro h₁ (And.intro h₃ (And.intro h₂ h₄))

def Neighbor (b : Bool) (v : Pt) :=
  v = a.step b ∨ v = -a.step b ∨ v = turn (a.step b) ∨ v = -turn (a.step b)

theorem differences (b : Bool) {v : Pt} (h : a.Neighbor b v) :
    ∃ w, a.Neighbor (!b) w ∧ 0 < Grid.dist (v+w) 0 ∧ Grid.dist (v+w) 0 < a.D := by
  have hr := a.range
  have hd : a.D = 2*a.k+a.r-2 := rfl
  rcases h with rfl|rfl|rfl|rfl
  · refine ⟨-a.step (!b),Or.inr (Or.inl rfl),?_⟩
    cases b <;> simp [step,Grid.dist,long] <;> omega
  · refine ⟨a.step (!b),Or.inl rfl,?_⟩
    cases b <;> simp [step,Grid.dist,long] <;> omega
  · refine ⟨-turn (a.step (!b)),Or.inr (Or.inr (Or.inr rfl)),?_⟩
    cases b <;> simp [step,turn,Grid.dist,long] <;> omega
  · refine ⟨turn (a.step (!b)),Or.inr (Or.inr (Or.inl rfl)),?_⟩
    cases b <;> simp [step,turn,Grid.dist,long] <;> omega

theorem from_cross {b : Bool} (h : Cross T p (a.step b)) {v : Pt} (hv : a.Neighbor b v) :
    p+v ∈ T := by
  rcases hv with rfl|rfl|rfl|rfl
  · exact h.1
  · rw [← sub_eq_add_neg]; exact h.2.1
  · exact h.2.2.1
  · rw [← sub_eq_add_neg]; exact h.2.2.2

theorem propagate (hf : a.Perfect T) (hc : Covers a.t a.r T) (hp : p ∈ T)
    {b : Bool} (hs : Cross T p (a.step b)) {v : Pt} (hv : a.Neighbor b v) :
    p+v ∈ T ∧ Cross T (p+v) (a.step b) := by
  have hq := a.from_cross hs hv
  refine ⟨hq,?_⟩
  obtain ⟨c,he⟩ := a.cross hf hc hq
  by_cases hh : c = b
  · rwa [← hh]
  have : c = !b := by cases c <;> cases b <;> simp_all
  subst c
  obtain ⟨w,hw,hl,hu⟩ := a.differences _ hv
  have hn := a.from_cross he hw
  have hd : Grid.dist (p+v+w) p = Grid.dist (v+w) 0 := by simp [Grid.dist,add_assoc]
  have hne : p ≠ p+v+w := by rw [Ne,eq_comm,← zero_iff,hd]; omega
  have := a.far_apart hf hc hp hn hne
  omega

end Spec
end Broadcast.Shell
end
