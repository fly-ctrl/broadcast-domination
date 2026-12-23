import Broadcast.AxialRules
/-! The two layer types alternate with gaps two, then one, in the
orientation selected by the crossing argument. -/
namespace Broadcast.D34
open Grid Packed

def lowLevel (k i : ℤ) := k+3*i-1
def highLevel (k i : ℤ) := k+3*i+1

structure Levels (b : Bool) (T : Set Pt) (k : ℤ) : Prop where
  only : ∀ p ∈ T, ∃ i, level b p=lowLevel k i ∨ level b p=highLevel k i
  lower : ∀ i x, strand b x (lowLevel k i) ∈ T →
    (∃ h : Bool, strand b (x+2*digit h) (highLevel k i) ∈ T) ∧
    Occupied b T (highLevel k (i-1))
  upper : ∀ i x, strand b x (highLevel k i) ∈ T →
    strand b (x-1) (lowLevel k (i+1)) ∈ T ∧ Occupied b T (lowLevel k i)

variable {T : Set Pt} {b : Bool} {k i : ℤ}

theorem levels (h : Minimizer 3 4 T) (ha : ∀ p ∈ T, photo medium T p ∈ axial b) :
    ∃ k, Levels b T k := by
  obtain ⟨o,ho,_⟩ := supplier h.2.1 (by decide) 0
  obtain ⟨k,hk⟩ := common h ha _ ho
  have hh (p) (hp : p ∈ T) := List.all_eq_true.mp (axial_pairs b) _ (ha p hp)
  refine ⟨k,?_,?_,?_⟩
  · intro p hp
    let e := elevation b (photo medium T p)
    refine ⟨(level b p-k-e)/3,?_⟩
    have he := hk _ hp
    unfold e lowLevel highLevel
    rcases kind b (photo medium T p) with hu|hu <;> omega
  · intro i x hx
    have h₁ := hh _ hx
    have h₂ := hk _ hx
    rw [level_strand] at h₂
    have he : elevation b (photo medium T (strand b x (lowLevel k i))) = -1 := by
      have := kind b (photo medium T (strand b x (lowLevel k i)))
      unfold lowLevel at *
      omega
    rw [pairedRule,if_pos he,Bool.and_eq_true,Bool.or_eq_true] at h₁
    constructor
    · rcases h₁.1 with h₃|h₃
      · refine ⟨false,?_⟩
        have hu := (read_entry medium_sub h₃).mpr rfl
        rw [← strand_add,show lowLevel k i+2=highLevel k i by unfold lowLevel highLevel;omega] at hu
        exact hu
      · refine ⟨true,?_⟩
        have hu := (read_entry medium_sub h₃).mpr rfl
        rw [← strand_add,show lowLevel k i+2=highLevel k i by unfold lowLevel highLevel;omega] at hu
        exact hu
    · have hu := (read_entry medium_sub h₁.2).mpr rfl
      rw [← strand_add,show lowLevel k i+ -1=highLevel k (i-1) by unfold lowLevel highLevel;omega] at hu
      exact ⟨_,hu⟩
  · intro i x hx
    have h₁ := hh _ hx
    have h₂ := hk _ hx
    rw [level_strand] at h₂
    have he : elevation b (photo medium T (strand b x (highLevel k i))) ≠ -1 := by
      unfold highLevel at *
      omega
    rw [pairedRule,if_neg he,Bool.and_eq_true] at h₁
    have hu := (read_entry medium_sub h₁.1).mpr rfl
    have hv := on_level medium_sub h₁.2
    rw [← strand_add,show highLevel k i+1=lowLevel k (i+1) by unfold lowLevel highLevel;omega] at hu
    rw [level_strand,show highLevel k i+ -2=lowLevel k i by unfold lowLevel highLevel;omega] at hv
    exact ⟨hu,hv⟩

theorem Levels.complete (h : Levels b T k) (ht : T.Nonempty) (i : ℤ) :
    Occupied b T (lowLevel k i) := by
  have backward (j) (hj : Occupied b T (lowLevel k j)) : Occupied b T (lowLevel k (j-1)) := by
    obtain ⟨x,hx⟩ := hj
    obtain ⟨y,hy⟩ := (h.lower _ _ hx).2
    exact (h.upper _ _ hy).2
  have forward (j) (hj : Occupied b T (lowLevel k j)) : Occupied b T (lowLevel k (j+1)) := by
    obtain ⟨x,hx⟩ := hj
    obtain ⟨_,hy⟩ := (h.lower _ _ hx).1
    exact ⟨_,(h.upper _ _ hy).1⟩
  obtain ⟨p,hp⟩ := ht
  obtain ⟨j,hj⟩ := h.only p hp
  have ha : Occupied b T (lowLevel k j) := by
    have hh := occupied b hp
    rcases hj with he|he
    · rwa [← he]
    · rw [he] at hh
      obtain ⟨x,hx⟩ := hh
      exact (h.upper _ _ hx).2
  have hh (n : ℤ) : Occupied b T (lowLevel k (j+n)) := by
    induction n using Int.induction_on with
    | zero => simpa
    | succ m ih => simpa [add_assoc] using forward _ ih
    | pred m ih => simpa [sub_eq_add_neg,add_assoc] using backward _ ih
  simpa using hh (i-j)

end Broadcast.D34
