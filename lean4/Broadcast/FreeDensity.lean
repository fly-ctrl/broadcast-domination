import Broadcast.LevelCount
/-! The density computations do not use periodicity of the sequences,
and the pair density does not even require the phase recurrence. -/
open Finset
noncomputable section
namespace Broadcast.Grid

variable (h : ℤ → Bool) (a : ℤ → ℤ)
theorem pair_lower (i x : ℤ) :
    strand true x (3*i-1) ∈ pairs h a ↔ x%3=(a i-digit (h i))%3 := by
  constructor
  · rintro ⟨j,⟨hj,hx⟩|⟨hj,hx⟩⟩
    · have he : i=j := by simp [strand] at hj;omega
      exact he.symm ▸ hx
    · simp [strand] at hj
      omega
  · intro hx
    exact ⟨i,Or.inl ⟨by simp [strand],hx⟩⟩

theorem pair_upper (i x : ℤ) :
    strand true x (3*i+1) ∈ pairs h a ↔ x%3=(a i+digit (h i))%3 := by
  constructor
  · rintro ⟨j,⟨hj,hx⟩|⟨hj,hx⟩⟩
    · simp [strand] at hj
      omega
    · have he : i=j := by simp [strand] at hj;omega
      exact he.symm ▸ hx
  · intro hx
    exact ⟨i,Or.inr ⟨by simp [strand],hx⟩⟩

theorem chain_visits (x l : ℤ) :
    visitsAlong false (chain h) 2 x l = if l%5=0 then 1 else 0 := by
  split
  next he =>
    let i := l/5
    have hh : l=5*i := by unfold i;omega
    rw [hh]
    refine visits_iff (a:=digit (h i)) (by decide) ?_ x
    intro y
    have := digit_bounds (h i)
    rw [chain_at,Int.emod_eq_of_lt (a:=digit (h i)) (by omega) (by omega)]
    norm_num
  next he =>
    apply visits_none
    rintro ⟨y,i,hi,_⟩
    simp [strand] at hi;omega

theorem pairs_visits (x l : ℤ) :
    visitsAlong true (pairs h a) 3 x l = if l%3=0 then 0 else 1 := by
  split
  next he =>
    apply visits_none
    rintro ⟨y,i,⟨hi,_⟩|⟨hi,_⟩⟩ <;> simp [strand] at hi <;> omega
  next he =>
    rcases show l = 3*(l/3+1)-1 ∨ l = 3*(l/3)+1 by omega with hh|hh
    · rw [hh]
      exact visits_iff (by decide) (pair_lower h a _) x
    · rw [hh]
      exact visits_iff (by decide) (pair_upper h a _) x

theorem chain_density : density (chain h)=1/10 := by
  have hh (p : Pt) : ∑ j ∈ range 5, visitsAlong false (chain h) 2 p.1 (level false p+j) = 1 := by
    simp only [sum_range_succ,sum_range_zero,chain_visits]
    push_cast
    split_ifs <;> omega
  refine (stencil_density (T:=chain h) (l:=5) (d:=2) (c:=1) (k:=7) (by decide) (by decide)
    (fun j i => strand false i j) ?_ ?_).trans (by norm_num)
  · intro j hj i hi; simp [mem_box,strand];omega
  · intro p
    refine Eq.trans ?_ (hh p)
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [add_strand]

theorem pairs_density : density (pairs h a)=2/9 := by
  have hh (p : Pt) : ∑ j ∈ range 3, visitsAlong true (pairs h a) 3 p.1 (level true p+j) = 2 := by
    simp only [sum_range_succ,sum_range_zero,pairs_visits]
    push_cast
    split_ifs <;> omega
  refine (stencil_density (T:=pairs h a) (l:=3) (d:=3) (c:=2) (k:=5) (by decide) (by decide)
    (fun j i => strand true i j) ?_ ?_).trans (by norm_num)
  · intro j hj i hi; simp [mem_box,strand];omega
  · intro p
    refine Eq.trans ?_ (hh p)
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [add_strand]

end Broadcast.Grid
end
