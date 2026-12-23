import Broadcast.GridOrbit
import Broadcast.Margin
import Broadcast.ShortTight
/-! Rigid motions of arbitrary grid patterns preserve upper density,
periodicity and coverage, including for nonlattice patterns. -/
open Finset
noncomputable section
namespace Broadcast.Grid
variable {t r : ℕ} {T : Set Pt}

theorem turn_back (s : Plane.Motion) (x : Pt) : motion s.inv (motion s x) = x := by
  apply Plane.embed_injective
  simp [embed_motion]

theorem turn_forward (s : Plane.Motion) (x : Pt) : motion s (motion s.inv x) = x := by
  apply Plane.embed_injective
  simp [embed_motion]

theorem motion_add (s : Plane.Motion) (x y : Pt) :
    motion s (x+y) = motion s x + motion s y := by
  rcases s with ⟨_|_,_|_,_|_⟩ <;> ext <;> simp [motion,intFlip,add_comm]

theorem motion_sub (s : Plane.Motion) (x y : Pt) :
    motion s (x-y) = motion s x - motion s y := by
  rw [eq_sub_iff_add_eq,← motion_add,sub_add_cancel]

theorem in_move (a : Pt) (s : Plane.Motion) (x : Pt) :
    x ∈ move a s T ↔ motion s.inv (x-a) ∈ T := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa [turn_back]
  · exact fun h => ⟨_,h,by dsimp; rw [turn_forward,add_sub_cancel]⟩

theorem move_back (a : Pt) (s : Plane.Motion) :
    move (-motion s.inv a) s.inv (move a s T) = T := by
  have he (x : Pt) : -motion s.inv a + motion s.inv (a+motion s x) = x := by
    rw [motion_add,turn_back,neg_add_cancel_left]
  simp [move,Set.image_image,he]

theorem move_covers (h : Covers t r T) (a : Pt) (s : Plane.Motion) :
    Covers t r (move a s T) := by
  have ha : place a true (motion s '' T) = move a s T := by
    ext q
    simp only [place,Set.mem_ofPred,reflect,if_true,Set.mem_image,move]
    constructor
    · rintro ⟨p,hp,he⟩
      exact ⟨_,hp,by rw [he,add_sub_cancel]⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨_,hp,by abel⟩
  rw [← ha]
  exact place_covers (motion_covers h s) _ _

theorem IsPeriod.move {u : Pt} (h : IsPeriod T u) (a : Pt) (s : Plane.Motion) :
    IsPeriod (Grid.move a s T) (motion s u) := by
  intro x
  rw [in_move,in_move,show x+motion s u-a=x-a+motion s u by abel,
    motion_add,turn_back,h]

theorem DoublyPeriodic.move (h : DoublyPeriodic T) (a : Pt) (s : Plane.Motion) :
    DoublyPeriodic (Grid.move a s T) := by
  obtain ⟨u,v,hd,hu,hv⟩ := h
  refine ⟨_,_,?_,hu.move a s,hv.move a s⟩
  rcases s with ⟨_|_,_|_,_|_⟩ <;> simp [motion,intFlip,det] at * <;> grind

theorem periodic_move (a : Pt) (s : Plane.Motion) :
    DoublyPeriodic (move a s T) ↔ DoublyPeriodic T := by
  refine ⟨fun h => ?_,fun h => h.move _ _⟩
  simpa only [move_back] using h.move (-motion s.inv a) s.inv

theorem move_density_le (a : Pt) (s : Plane.Motion) :
    density (move a s T) ≤ density T := by
  have hi (n : ℕ) : (sites (move a s T) n).card ≤
      (sites T (n+(dist a 0 + 1))).card := by
    apply card_le_card_of_injOn (fun x => motion s.inv (x-a))
    · intro x hx
      obtain ⟨hb,ht⟩ := mem_sites.mp hx
      refine mem_sites.mpr ⟨?_,(in_move _ _ _).mp ht⟩
      rw [mem_box] at hb ⊢
      generalize s.inv = u
      rcases u with ⟨_|_,_|_,_|_⟩ <;> simp [motion,intFlip,dist,abs_eq_max_neg] <;> omega
    · exact fun _ _ _ _ he => sub_left_inj.mp (motion_inj _ he)
  simpa using (relative_count (T:=move a s T) (U:=T) (b:=0) (c:=1) zero_le_one
    (dist a 0+1) (fun n _ => by simpa using hi n))

theorem move_density (a : Pt) (s : Plane.Motion) :
    density (move a s T) = density T := by
  refine le_antisymm (move_density_le _ _) ?_
  simpa only [move_back] using (move_density_le (T:=move a s T) (-motion s.inv a) s.inv)

theorem Minimizer.move (h : Minimizer t r T) (a : Pt) (s : Plane.Motion) :
    Minimizer t r (Grid.move a s T) :=
  ⟨h.1.move _ _,move_covers h.2.1 _ _,(move_density _ _).trans h.2.2⟩

end Broadcast.Grid
end
