import Broadcast.Results
/-! §24. Recheck the comparison for all thirteen diagonal entries
against the proved optimum in the standard class. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid
namespace Diagonal
open Index

def exampleSet (t : ℕ) := if t=3 then cyclic 17 4 {0,3,10} else towers t
def ties : Finset ℕ := {4,6,14}

theorem example_cover {t : ℕ} (ht : 3≤t) : Covers t t (exampleSet t) := by
  rcases ht.eq_or_lt with rfl|h
  · exact mod17.1
  · rw [exampleSet,if_neg h.ne']
    exact grid_cover h

def factor (t : ℕ) : ℤ := if t=6 then 44 else H₃ t t

theorem factor_eq (t : ℕ) : (factor t:ℝ)=Diagonal.D t := by
  by_cases h : t=6
  · subst t;norm_num [factor,Diagonal.D,k,d,e]
  · rw [factor,if_neg h,diagonal_eq h]

theorem entries : ∀ t : Fin 16, 4≤t.val →
    (if t.val ∈ ties then factor t.val=target t.val t.val
     else target t.val t.val < factor t.val) := by decide +kernel

theorem compare_standard {t : ℕ} (ht : 3≤t) (hu : t≤15) :
    if t∈ties then density (exampleSet t)=deltaStandard t t
    else density (exampleSet t)<deltaStandard t t := by
  have h : Index.Range t t := ⟨ht,by omega,le_rfl⟩
  rw [exact_I ht h.hr le_rfl]
  rcases ht.eq_or_lt with rfl|hh
  · rw [exampleSet,if_pos rfl,mod17.2,if_neg (by decide),show target 3 3=10 by decide +kernel]
    norm_num
  rw [exampleSet,if_neg hh.ne',density_eq hh,←factor_eq]
  have he := entries ⟨t,by omega⟩ hh
  dsimp only at he
  split_ifs at he ⊢
  · rw [he]
  · exact div_lt_div_of_pos_left (by norm_num) (by exact_mod_cast h.target_pos)
      (by exact_mod_cast he)

def improvements := (Icc 3 15).filter fun t => density (exampleSet t)<deltaStandard t t

theorem ten : improvements=(Icc 3 15) \ ties ∧ improvements.card=10 := by
  have he : improvements=(Icc 3 15) \ ties := by
    ext t
    rw [improvements,mem_filter,mem_sdiff]
    apply and_congr_right
    intro ht
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp ht
    have ho := compare_standard h₁ h₂
    split at ho
    · rename_i h; simp [h,ho]
    · rename_i h; simp [h,ho]
  exact ⟨he,by rw [he];decide +kernel⟩

end Diagonal
end Broadcast.Grid
end
