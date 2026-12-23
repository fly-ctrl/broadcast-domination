import Broadcast.ShortTight
/-! Witnesses for movement near a tower. The table may request one
intermediate tower whose neighbor constraints force the second step. -/
namespace Broadcast.Packed
open Grid

def Hop (M k : ℕ) (R : List Bond) (m x : ℕ) (w : ℕ × ℕ) :=
  M.testBit w.2 &&
  (if w.1=504 then m.testBit w.2 else
    M.testBit w.1 && R.any (fun b => b.key == m && b.id == w.1 &&
      b.targets.all (fun n => n.testBit w.2))) &&
  decide (Grid.dist (coord w.1+coord w.2) (coord x) ≤ k)

variable {M k : ℕ} {T : Set Pt} {R : List Bond} {p : Pt}
theorem hop {x : ℕ} {w : ℕ × ℕ} (hm : Radius M (2*k)) (hp : p ∈ T)
    (h : Tracks M T p R) (hv : Hop M k R (photo M T p) x w=true) :
    ∃ z ∈ T, Grid.dist p z ≤ 2*k ∧ ∃ q ∈ T, Grid.dist z q ≤ 2*k ∧
      Grid.dist q (p+coord x) ≤ k := by
  obtain ⟨i,j⟩ := w
  simp only [Hop,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨hj,hh⟩,hd⟩ := hv
  have hn : p+coord i ∈ T ∧ Grid.dist 0 (coord i) ≤ 2*k ∧
      (photo M T (p+coord i)).testBit j=true := by
    split at hh
    next he =>
      subst i
      rw [show coord 504 = 0 by decide +kernel,add_zero]
      exact ⟨hp,by simp [Grid.dist],hh⟩
    next =>
      rw [Bool.and_eq_true,List.any_eq_true] at hh
      obtain ⟨hi,b,hb,ha⟩ := hh
      simp only [Bool.and_eq_true,beq_iff_eq] at ha
      have hx := h b hb ha.1.1.symm
      rw [ha.1.2] at hx
      exact ⟨hx.1,hm.fits _ hi,List.all_eq_true.mp ha.2 _ hx.2⟩
  refine ⟨_,hn.1,?_,_,(photo_bit hm.bounded hj).mp hn.2.2,?_,?_⟩
  · simpa [Grid.dist] using hn.2.1
  · simpa [Grid.dist] using hm.fits _ hj
  · simpa [Grid.dist,add_assoc] using hd

def checkHops (M k : ℕ) (R : List Bond) (m : ℕ) : List ℕ → List (ℕ × ℕ) → Bool
  | [],_ => true
  | _,[] => false
  | x::xs,w::ws => Hop M k R m x w && checkHops M k R m xs ws

theorem get_hop {m x : ℕ} {X : List ℕ} {W : List (ℕ × ℕ)}
    (h : checkHops M k R m X W=true) (hx : x ∈ X) :
    ∃ w, Hop M k R m x w=true := by
  induction X generalizing W with
  | nil => cases hx
  | cons i L ih =>
    cases W with
    | nil => cases h
    | cons w W =>
      rw [checkHops,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨_,h.1⟩
      · exact ih h.2 hx

def positionsFor (k : ℕ) := allIDs.filter (fun i => decide (Grid.dist 0 (coord i) ≤ k+1))

def WalkTable (M k : ℕ) (L : List ℕ) (R : List Bond)
    (A : List (ℕ × List (ℕ × ℕ))) :=
  L.all (fun m => A.any (fun b => b.1 == m && checkHops M k R m (positionsFor k) b.2))

theorem use_walk {L : List ℕ} {A : List (ℕ × List (ℕ × ℕ))}
    (hm : Radius M (2*k)) (ht : k ≤ 5)
    (hv : WalkTable M k L R A=true) (hp : p ∈ T) (h : Constrained M L R T p) :
    CanWalk T k p := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := big_ball.locate (p:=p) (x:=x) (by omega)
  have hu : i ∈ positionsFor k := by
    rw [← big_ids] at hi
    apply List.mem_filter.mpr
    refine ⟨(test_word _ _).mp hi,decide_eq_true ?_⟩
    simpa [Grid.dist] using hx
  obtain ⟨b,_,hb⟩ := List.any_eq_true.mp (List.all_eq_true.mp hv _ h.1)
  obtain ⟨w,hw⟩ := get_hop ((Bool.and_eq_true _ _).mp hb).2 hu
  exact hop hm hp h.2 hw

end Broadcast.Packed
