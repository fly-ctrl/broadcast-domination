import Broadcast.WalkTable
/-! Rigidity is a comparison of two neighborhoods. They satisfy the
same neighbor constraints, and agree at one tower on all bits. -/
namespace Broadcast.Packed
open Grid

def singleTarget (D : List ℕ) (b : Bond) : Bool := match b.targets with
  | [n] => D.contains n
  | _ => false

def Determined (D : List ℕ) (R : List Bond) :=
  D.all (fun m => allIDs.all fun i => i == 504 || !m.testBit i ||
    R.any (fun e => e.key == m && e.id == i && singleTarget D e))

variable {M k : ℕ} {T U : Set Pt} {R : List Bond} {D L : List ℕ} {p q o : Pt} {s : ℕ}

theorem single_eq {b : Bond} (hs : singleTarget D b=true)
    {m n : ℕ} (hm : m ∈ b.targets) (hn : n ∈ b.targets) : m ∈ D ∧ m=n := by
  rw [singleTarget] at hs
  split at hs
  next x hx =>
    rw [hx,List.mem_singleton] at hm hn
    exact ⟨hm.symm ▸ List.contains_iff_mem.mp hs,hm.trans hn.symm⟩
  next => cases hs

def Same (M : ℕ) (D : List ℕ) (T U : Set Pt) (p : Pt) :=
  p ∈ U ∧ photo M T p ∈ D ∧ photo M T p = photo M U p

theorem same_next (hm : Radius M k) (hd : Determined D R=true)
    (ht : Tracks M T p R) (hu : Tracks M U p R) (he : Same M D T U p)
    (hq : q ∈ T) (hx : Grid.dist p q ≤ k) : Same M D T U q := by
  obtain ⟨i,hi,rfl⟩ := hm.locate hx
  have ha : i ∈ allIDs := by
    apply (test_word _ _).mp
    rw [big_ids]
    exact hm.bounded i hi
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hd _ he.2.1) i ha
  have hm' := (photo_bit hm.bounded hi).mpr hq
  simp only [hm',Bool.not_true,Bool.or_false,Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at hh
  rcases hh with rfl|⟨e,he',hf⟩
  · simpa [show coord 504 = 0 by decide +kernel] using he
  simp only [Bool.and_eq_true,beq_iff_eq] at hf
  have h₁ := ht _ he' hf.1.1.symm
  have h₂ := hu _ he' (he.2.2.symm.trans hf.1.1.symm)
  rw [hf.1.2] at h₁ h₂
  exact ⟨h₂.1,single_eq hf.2 h₁.2 h₂.2⟩

def Match (T U : Set Pt) (o : Pt) (s : ℕ) :=
  ∀ x, Grid.dist o x ≤ s → (x ∈ T ↔ x ∈ U)

theorem match_ball (hm : Radius M (2*k)) (hd : Determined D R=true)
    (hw : ∀ p ∈ T, Constrained M L R T p → CanWalk T k p)
    (ht : Within T o (s+3*k) (Constrained M L R T))
    (hu : ∀ p ∈ U, Tracks M U p R)
    (hi : ∃ p ∈ T, Grid.dist o p ≤ k ∧ Same M D T U p) : Match T U o s := by
  have hh : ∀ x, Grid.dist o x ≤ s → ∃ p ∈ T, Grid.dist x p ≤ k ∧ Same M D T U p := by
    refine walk hi (fun p hp hx _ => hw p hp (ht p hp (by omega))) ?_
    intro p hp hx he q hq hy
    exact same_next hm hd (ht p hp hx).2 (hu p he.1) he hq hy
  intro x hx
  obtain ⟨p,_,hd,he⟩ := hh _ hx
  exact hm.agree (by rw [Shell.symm]; omega) he.2.2

theorem match_global (hm : Radius M (2*k)) (hd : Determined D R=true)
    (hw : ∀ p ∈ T, Constrained M L R T p → CanWalk T k p)
    (ht : ∀ p ∈ T, Constrained M L R T p) (hu : ∀ p ∈ U, Tracks M U p R)
    (hp : p ∈ T) (hi : Same M D T U p) : T=U := by
  ext x
  exact match_ball (o:=p) (s:=Grid.dist p x) hm hd hw (fun y hy _ => ht y hy) hu
    ⟨p,hp,by simp [Grid.dist],hi⟩ x le_rfl

end Broadcast.Packed
