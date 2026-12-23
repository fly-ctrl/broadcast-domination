import Broadcast.LocalWalk
import Broadcast.Filters
/-! Matching the bit mask with the full metric ball in both directions. -/
namespace Broadcast.Packed
open Grid

structure Radius (M k : ℕ) : Prop where
  bounded : M ≼ₘ big
  fits : ∀ i, M.testBit i=true → Grid.dist 0 (coord i) ≤ k
  reads : ∀ d, Grid.dist 0 d ≤ k → ∃ i, M.testBit i=true ∧ coord i=d

def index (d : Pt) := 6*((6+d.1).toNat+13*(6+d.2).toNat)

set_option maxHeartbeats 2100000 in
theorem small_stencils : ∀ i j : Fin 13,
    let d : Pt := ((i:ℕ)-(6:ℤ),(j:ℕ)-(6:ℤ))
    coord (index d) = d ∧
    (Grid.dist 0 d ≤ 4 → medium.testBit (index d)=true) ∧
    (Grid.dist 0 d ≤ 6 → big.testBit (index d)=true) := by decide +kernel

theorem index_ok {d : Pt} (h : Grid.dist 0 d ≤ 6) :
    coord (index d) = d ∧
    (Grid.dist 0 d ≤ 4 → medium.testBit (index d)=true) ∧ big.testBit (index d)=true := by
  obtain ⟨x,y⟩ := d
  have hh := h
  simp [Grid.dist] at hh
  have ha := small_stencils ⟨(6+x).toNat,by omega⟩ ⟨(6+y).toNat,by omega⟩
  dsimp only at ha
  rw [show ((6+x).toNat:ℤ)-6=x by omega,show ((6+y).toNat:ℤ)-6=y by omega] at ha
  exact ⟨ha.1,ha.2.1,ha.2.2 h⟩

theorem medium_ball : Radius medium 4 := by
  refine ⟨medium_sub,?_,?_⟩
  · have hh : Branch.marks.all (fun i => decide (Grid.dist 0 (coord i) ≤ 4))=true :=
      by decide +kernel
    intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp hh i ((test_word _ i).mp hi))
  · intro d hd
    have hh := index_ok (d:=d) (by omega)
    exact ⟨_,hh.2.1 hd,hh.1⟩

theorem big_ball : Radius big 6 := by
  refine ⟨sub_iff.mpr (Nat.and_self _),?_,?_⟩
  · have hh : allIDs.all (fun i => decide (Grid.dist 0 (coord i) ≤ 6))=true :=
      by decide +kernel
    intro i hi
    rw [← big_ids] at hi
    exact of_decide_eq_true (List.all_eq_true.mp hh i ((test_word _ i).mp hi))
  · intro d hd
    exact ⟨_,(index_ok hd).2.2,(index_ok hd).1⟩

variable {M k : ℕ} {T U : Set Pt} {p x o : Pt} {s : ℕ}
theorem Radius.locate (h : Radius M k) (hd : Grid.dist p x ≤ k) :
    ∃ i, M.testBit i = true ∧ p+coord i=x := by
  have hh : Grid.dist 0 (x-p) ≤ k := by simpa [Grid.dist] using hd
  obtain ⟨i,hi,he⟩ := h.reads _ hh
  exact ⟨i,hi,by rw [he,add_sub_cancel]⟩

theorem Radius.agree (h : Radius M k) (hd : Grid.dist p x ≤ k)
    (he : photo M T p = photo M U p) : x ∈ T ↔ x ∈ U := by
  obtain ⟨i,hi,rfl⟩ := h.locate hd
  rw [← photo_bit h.bounded hi,← photo_bit h.bounded hi,he]

theorem Radius.recede (h : Radius M k) {P : Pt → Prop} (ha : Within T o (s+k) P)
    (hd : Grid.dist o p ≤ s) {i : ℕ} (hi : M.testBit i=true) (ht : p+coord i ∈ T) :
    P (p+coord i) := by
  refine ha _ ht ((Shell.triangle _ _ p).trans (Nat.add_le_add hd ?_))
  simpa [Grid.dist] using h.fits _ hi

theorem filter_locally {K J : Dict} {L : List FilterRule} (h : Radius M k)
    (hp : Filtered M K J L = true) (hc : Within T o (s+k) fun p => Hit K (photo M T p)) :
    Within T o s fun p => Hit J (photo M T p) :=
  fun p ht hd => filtered h.bounded hp (hc p ht (by omega)) (fun _ => h.recede hc hd)

theorem read_locally {K : Dict} {L : List ℕ}
    (hp : K.every (fun m => L.contains m)=true)
    (hc : Within T o s fun p => Hit K (photo M T p)) :
    Within T o s fun p => photo M T p ∈ L :=
  fun p ht hd => read_of_hit hp (hc p ht hd)

theorem follow_locally {L : List ℕ} {D : List Overlap} {R : List Bond}
    (h : Radius M k) (hp : Bonds M L D R=true)
    (hc : Within T o (s+k) fun p => photo M T p ∈ L) :
    Within T o s fun p => Tracks M T p R :=
  fun _ _ hd => follow h.bounded hp (fun _ => h.recede hc hd)

end Broadcast.Packed
