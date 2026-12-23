import Broadcast.Move
import Broadcast.Determined
/-! Explicitly link each deterministic key to a genuine extremizer.
Every occupied and unoccupied site in the ball is checked. -/
namespace Broadcast.Packed
open Grid
noncomputable section

structure Template where
  key : ℕ
  center : Pt
  s : Plane.Motion

def Template.check (M : ℕ) (f : Pt → Bool) (w : Template) :=
  f w.center && allIDs.all (fun i => !M.testBit i ||
    (w.key.testBit i == f (w.center + motion w.s (coord i))))

def Gallery (M : ℕ) (D : List ℕ) (f : Pt → Bool) (W : List Template) :=
  W.all (Template.check M f) &&
  D.all fun m => W.any fun w => w.key == m

variable {M : ℕ} {D : List ℕ} {T U : Set Pt} {p : Pt} {W : List Template}

theorem photo_subset (M : ℕ) (T : Set Pt) (p : Pt) : photo M T p ≼ₘ M :=
  below_right _ _

theorem photo_equal (hm : M ≼ₘ big)
    (h : ∀ i, M.testBit i=true → ((photo M T p).testBit i=true ↔ p+coord i ∈ U)) :
    photo M T p = photo M U p := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  by_cases hi : M.testBit i=true
  · exact (h i hi).trans (photo_bit hm hi).symm
  · exact ⟨fun ha => (hi (photo_subset M T p i ha)).elim,
      fun ha => (hi (photo_subset M U p i ha)).elim⟩

def around (p : Pt) (w : Template) (U : Set Pt) :=
  Grid.move (p-motion w.s.inv w.center) w.s.inv U

theorem around_iff (p : Pt) (w : Template) (U : Set Pt) (d : Pt) :
    p+d ∈ around p w U ↔ w.center+motion w.s d ∈ U := by
  have hi : w.s.inv.inv = w.s := by
    generalize w.s = s
    rcases s with ⟨_|_,_,_⟩ <;> rfl
  rw [around,in_move,hi,show p+d-(p-motion w.s.inv w.center) =
      motion w.s.inv w.center + d by abel,motion_add,turn_forward]

theorem gallery {f : Pt → Bool} (hm : M ≼ₘ big)
    (h : Gallery M D f W=true) (hf : ∀ x, f x=true ↔ x ∈ U)
    (hd : photo M T p ∈ D) :
    ∃ a s, Same M D T (Grid.move a s U) p := by
  rw [Gallery,Bool.and_eq_true] at h
  obtain ⟨w,hw,hk⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.2 _ hd)
  rw [beq_iff_eq] at hk
  have hn := List.all_eq_true.mp h.1 _ hw
  rw [Template.check,Bool.and_eq_true] at hn
  refine ⟨p-motion w.s.inv w.center,w.s.inv,?_,hd,?_⟩
  · change p ∈ around p w U
    simpa only [add_zero,show motion w.s 0=0 by
      generalize w.s = s; rcases s with ⟨_|_,_|_,_|_⟩ <;> simp [motion,intFlip]]
      using (around_iff p w U 0).mpr (by
        have he : motion w.s 0=0 := by
          generalize w.s = s; rcases s with ⟨_|_,_|_,_|_⟩ <;> simp [motion,intFlip]
        rw [he,add_zero]; exact (hf _).mp hn.1)
  · apply photo_equal hm
    intro i hi
    have hi' : i ∈ allIDs := (test_word _ _).mp (by rw [big_ids]; exact hm i hi)
    have hb := List.all_eq_true.mp hn.2 i hi'
    simp only [hi,Bool.not_true,Bool.false_or,beq_iff_eq,hk] at hb
    change _ ↔ p+coord i ∈ around p w U
    rw [around_iff,hb,hf]

end
end Broadcast.Packed
