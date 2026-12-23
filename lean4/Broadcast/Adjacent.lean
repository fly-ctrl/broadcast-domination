import Broadcast.Snap
/-! Match the occupied AND unoccupied bits where two stars overlap.
Each candidate for rejection specifies one direction and an impossible
projection. Subsets of the overlap also give sound rejection tests. -/
namespace Broadcast.Packed
open Grid

structure Overlap where
  id : ℕ
  here : ℕ
  there : ℕ

namespace Overlap
variable {d : Overlap} {M : ℕ} {T : Set Pt} {p : Pt}

def check (M : ℕ) (d : Overlap) :=
  M.testBit d.id && d.here &&& M == d.here && d.there &&& M == d.there &&
    d.here &&& allowed d.id == d.here && (d.here <<< 504 == d.there <<< d.id)

def near (d : Overlap) (m : ℕ) := m &&& d.here
def far (d : Overlap) (n : ℕ) := ((n &&& d.there) <<< d.id) >>> 504

theorem property (h : d.check M = true) :
    M.testBit d.id = true ∧ d.here ≼ₘ M ∧ d.there ≼ₘ M ∧
      d.here ≼ₘ allowed d.id ∧ d.here <<< 504=d.there <<< d.id := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  simp only [sub_iff]
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

theorem visible (h : d.check M=true) (T : Set Pt) (p : Pt) :
    d.near (photo M T p) = d.far (photo M T (p+coord d.id)) := by
  obtain ⟨_,ha,hb,hc,he⟩ := property h
  have hh := slide hc he (view (indicator T) (p+coord d.id))
  rw [view_view,add_neg_cancel_right] at hh
  rw [near,far,photo,photo,snap,snap,Nat.and_assoc,Nat.and_comm M,sub_iff.mp ha,
    Nat.and_assoc,Nat.and_comm M,sub_iff.mp hb,← hh,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
    Nat.mul_div_cancel _ (by positivity)]

end Overlap

structure Deny where
  side : Overlap
  forbidden : Dict

def Deny.bad (m : ℕ) (u : Deny) : Bool :=
  m.testBit u.side.id && u.forbidden.atKey (u.side.near m) 0 == 1
def Deny.valid (M : ℕ) (K : Dict) (u : Deny) : Bool :=
  u.side.check M && K.every (fun n => u.forbidden.atKey (u.side.far n) 0 != 1)

def Prune (M : ℕ) (K J : Dict) (L : List Deny) : Bool :=
  L.all (Deny.valid M K) && K.every (fun m =>
    J.atKey m 0 == 1 || L.any (Deny.bad m))

theorem pass {M : ℕ} {K J : Dict} {L : List Deny} (hb : M ≼ₘ big)
    (hp : Prune M K J L = true) {T : Set Pt} {p : Pt} (hc : Hit K (photo M T p))
    (ht : ∀ i, M.testBit i=true → p+coord i ∈ T → Hit K (photo M T (p+coord i))) :
    Hit J (photo M T p) := by
  rw [Prune,Bool.and_eq_true] at hp
  have hj := hc.enforce hp.2
  rw [Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at hj
  rcases hj with he|⟨u,hu,hm⟩
  · exact he
  have hh := List.all_eq_true.mp hp.1 u hu
  rw [Deny.valid,Bool.and_eq_true] at hh
  rw [Deny.bad,Bool.and_eq_true,beq_iff_eq] at hm
  have hi := (Overlap.property hh.1).1
  have hn := ht _ hi ((photo_bit hb hi).mp hm.1)
  have hv := hn.enforce hh.2
  rw [bne_iff_ne,← Overlap.visible hh.1] at hv
  exact (hv hm.2).elim

theorem prune_all {M : ℕ} {K J : Dict} {L : List Deny} (hb : M ≼ₘ big)
    (hp : Prune M K J L = true) {T : Set Pt}
    (hc : ∀ p ∈ T, Hit K (photo M T p)) : ∀ p ∈ T, Hit J (photo M T p) :=
  fun p ht => pass hb hp (hc p ht) (fun _ _ => hc _)

end Broadcast.Packed
