import Broadcast.GridEdges
import Broadcast.Models
/-! The periodic equality assertion of Theorem A on the infinite grid.
The two generators are specified in the original coordinates. -/
noncomputable section
namespace Broadcast.Grid
open Plane Index
variable {t r : ℕ} {T U : Set Pt} {p : Pt}

theorem grid_cartesian (s : Motion)
    (he : uvSet T = shift (uv (embed p)) (s.act '' uvSet U)) :
    ∃ m, T = move p m U := by
  obtain ⟨m,hm⟩ := s.cartesian
  refine ⟨m,?_⟩
  apply Set.image_injective.mpr embed_injective
  have ha (x : Pt) : embed (p+motion m x) = embed p + m.act (embed x) := by
    rw [← embed_motion]; simp [embed]
  have hb := congrArg (Set.image xy) he
  simp only [uvSet,shift,Set.image_image,map_add,hm,xy_uv] at hb
  simpa only [move,Set.image_image,ha] using hb

def Tilted (t r : ℕ) (T : Set Pt) :=
  ∃ p s a b, AChoice r (D t r) a b ∧ T=move p s (form (D t r) b a (D t r))

theorem LongOpt.tilted (h : LongOpt t r T) (hr : 4 ≤ r) : Tilted t r T := by
  obtain ⟨p,hp⟩ := nonempty_of_cover h.hc (by omega)
  obtain ⟨a,b,s,ha,hi⟩ := h.incident hr hp false false
  have he := (h.net hr).rigid (uv_mem hp) (ha.widths s) hi
  obtain ⟨m,hm⟩ := CornerNet.mirror a b h.a.D s
  have hg : Parity h.a.D b a h.a.D := ⟨ha.pb.symm,ha.pa⟩
  rw [hm,← uv_twist] at he
  have hh : uvSet (form h.a.D b a h.a.D) = lattice (h.a.D,b) (-a,h.a.D) := hg.mapped
  rw [← hh] at he
  obtain ⟨u,hu⟩ := grid_cartesian _ he
  exact ⟨p,u,a,b,ha,hu⟩

theorem Tilted.optimal (hr : 4 ≤ r) (hd : 80*r ≤ 2*t-r) (h : Tilted t r T) :
    Single T ∧ DoublyPeriodic T ∧ Covers t r T ∧ density T=delta t r := by
  obtain ⟨p,s,a,b,ha,rfl⟩ := h
  have hg : Parity (D t r) b a (D t r) := ⟨ha.pb.symm,ha.pa⟩
  have ht : Range t r := ⟨by omega,by omega,by omega⟩
  have he : H (D t r) b a (D t r)=(D t r)^2+(F r:ℤ) := by
    rw [H,← ha.prod]; ring
  have hh : 0 < H (D t r) b a (D t r) := by rw [he]; have := ht.dpos; positivity
  have hn : Grid.det (Index.U (D t r) b) (V a (D t r)) ≠ 0 := by have := hg.det_eq; omega
  have ha' := ha.pa
  have hb' := ha.pb
  unfold D at ha' hb'
  have hc := (gap_family ht ha.left.le ha.right.le ha.size (by omega) (by omega)).2.1
  obtain ⟨hs,hc',hf⟩ := move_full p s hn hc
  refine ⟨hs,?_,hc',hf.trans ?_⟩
  · obtain ⟨x,u,v,hx,hz⟩ := hs
    rw [show move p s (form (D t r) b a (D t r))=coset x u v from hz]
    exact coset_periodic hx
  · rw [exact_A (by omega) hd]
    change density (form _ _ _ _) = _
    rw [hg.density_eq hh,he,D]
    push_cast; rfl

theorem classify_A (hr : 4 ≤ r) (hd : 80*r ≤ 2*t-r) (T : Set Pt) :
    DoublyPeriodic T ∧ Covers t r T ∧ density T=delta t r ↔ Tilted t r T :=
  ⟨fun ⟨hp,hc,he⟩ => (show LongOpt t r T from ⟨by omega,hd,hc,hp,he⟩).tilted hr,
    fun h => (h.optimal hr hd).2⟩

theorem periodic_A (hr : 4 ≤ r) (hd : 80*r ≤ 2*t-r)
    (hp : DoublyPeriodic T) (hc : Covers t r T) (he : density T=delta t r) :
    Single T := (((classify_A hr hd T).mp ⟨hp,hc,he⟩).optimal hr hd).1

end Broadcast.Grid
end
