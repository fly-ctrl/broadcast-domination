import Broadcast.Covolume
/-! Signed coordinate permutations describe the square symmetries of
the plane. They may be used in either set of coordinates. -/
open Finset
noncomputable section
namespace Broadcast.Plane

structure Motion where
  swap : Bool
  sx : Bool
  sy : Bool

def sign (b : Bool) (a : ℝ) := if b then -a else a

namespace Motion
def act (s : Motion) (p : Pt) : Pt :=
  if s.swap then (sign s.sx p.2,sign s.sy p.1) else (sign s.sx p.1,sign s.sy p.2)

def inv (s : Motion) := if s.swap then mk true s.sy s.sx else s

def ident : Motion := ⟨false,false,false⟩
@[simp] theorem ident_act (x : Pt) : ident.act x = x := rfl

theorem triangle (v : Pt) : ∃ s : Motion, 0 ≤ (s.act v).2 ∧ (s.act v).2 ≤ (s.act v).1 := by
  have hs (x : ℝ) : sign (decide (x<0)) x = |x| := by
    simp [sign]; split <;> rename_i h
    · exact (abs_of_neg h).symm
    · exact (abs_of_nonneg (le_of_not_gt h)).symm
  rcases le_total |v.1| |v.2| with h|h
  · exact ⟨mk true (decide (v.2<0)) (decide (v.1<0)),
      by simp [act,hs,h,abs_nonneg]⟩
  · exact ⟨mk false (decide (v.1<0)) (decide (v.2<0)),
      by simp [act,hs,h,abs_nonneg]⟩

variable (s : Motion) (x y : Pt)
@[simp] theorem inv_inv : s.inv.inv = s := by
  rcases s with ⟨_|_,a,b⟩ <;> rfl
@[simp] theorem inv_act : s.inv.act (s.act x) = x := by
  rcases s with ⟨_|_,_|_,_|_⟩ <;> simp [act,inv,sign]
@[simp] theorem act_inv : s.act (s.inv.act x) = x := by
  simpa using s.inv.inv_act x
@[simp] theorem zero : s.act 0 = 0 := by
  rcases s with ⟨_|_,_|_,_|_⟩ <;> simp [act,sign]
theorem inj : Function.Injective s.act := Function.LeftInverse.injective s.inv_act
theorem surj : Function.Surjective s.act := fun x => ⟨s.inv.act x,s.act_inv x⟩

theorem det_eq : |det (s.act x) (s.act y)| = |det x y| := by
  rw [← sq_eq_sq_iff_abs_eq_abs]
  rcases s with ⟨_|_,_|_,_|_⟩ <;> simp [act,sign,det] <;> ring

theorem dist_eq : boxDist (s.act x) (s.act y) = boxDist x y := by
  have h (b : Bool) (u v : ℝ) : |sign b u-sign b v| = |u-v| := by
    cases b
    · rfl
    · rw [show sign true u-sign true v=-(u-v) by simp [sign]; ring,abs_neg]
  rcases s with ⟨_|_,a,b⟩ <;> simp [boxDist,act,h,max_comm]

theorem lattice_eq : s.act '' lattice x y = lattice (s.act x) (s.act y) := by
  have h (z : Pt) : s.act (mat x y z) = mat (s.act x) (s.act y) z := by
    rcases s with ⟨_|_,_|_,_|_⟩ <;> ext <;> simp [act,sign,mat_apply] <;> ring
  ext p
  constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨z,(h _).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,⟨z,rfl⟩,h _⟩

theorem served {t r : ℝ} {T : Set Pt} (h : ∀ x, Served t r T x) :
    ∀ x, Served t r (s.act '' T) x := by
  intro x
  obtain ⟨w,rfl⟩ := s.surj x
  exact (h w).map _ s.inj (fun _ hy => Set.mem_image_of_mem _ hy) (s.dist_eq w)

theorem cartesian : ∃ u : Motion, ∀ x, xy (s.act x) = u.act (xy x) := by
  rcases s with ⟨_|_,_|_,_|_⟩
  · exact ⟨ident,fun _ => rfl⟩
  · exact ⟨mk true false false,fun x => by ext <;> simp [act,sign,xy_apply]; ring⟩
  · exact ⟨mk true true true,fun x => by ext <;> simp [act,sign,xy_apply] <;> ring⟩
  · exact ⟨mk false true true,fun x => by ext <;> simp [act,sign,xy_apply] <;> ring⟩
  · exact ⟨mk false false true,fun x => by ext <;> simp [act,sign,xy_apply] <;> ring⟩
  · exact ⟨mk true true false,fun x => by ext <;> simp [act,sign,xy_apply] <;> ring⟩
  · exact ⟨mk true false true,fun x => by ext <;> simp [act,sign,xy_apply] <;> ring⟩
  · exact ⟨mk false true false,fun x => by ext <;> simp [act,sign,xy_apply] <;> ring⟩

end Motion

def size (v : Pt) := max |v.1| |v.2|

theorem size_pos {v : Pt} (h : v ≠ 0) : 0 < size v := by
  by_contra! h'
  rw [size,max_le_iff,abs_nonpos_iff,abs_nonpos_iff] at h'
  exact h (Prod.ext h'.1 h'.2)

theorem size_act (s : Motion) (x : Pt) : size (s.act x) = size x := by
  simpa [boxDist,size] using s.dist_eq x 0

def Shortest (L : Set Pt) (v : Pt) := v ∈ L ∧ v ≠ 0 ∧ ∀ u ∈ L, u ≠ 0 → size v ≤ size u

theorem Shortest.map {L v} (h : Shortest L v) (s : Motion) : Shortest (s.act '' L) (s.act v) := by
  refine ⟨Set.mem_image_of_mem _ h.1,fun e => h.2.1 (s.inj (e.trans s.zero.symm)),?_⟩
  rintro _ ⟨u,hu,rfl⟩ he
  rw [size_act,size_act]
  exact h.2.2 _ hu (fun e => he (e ▸ s.zero))

theorem shortest_exists {U V : Pt} (hd : det U V ≠ 0) : ∃ v, Shortest (lattice U V) v := by
  have hu : U ≠ 0 := fun h => hd (by simp [h,det])
  let s := {p ∈ lattice U V ∩ square (size U+1) | p ≠ 0}
  have hf : s.Finite := (lattice_local hd _ (by linarith [size_pos hu] : 0 ≤ size U+1)).subset (fun _ h => h.1)
  have hm (x) (hx : x ∈ lattice U V) (hn : x ≠ 0) (hb : size x ≤ size U) : x ∈ s := by
    refine ⟨⟨hx,square_mem.mpr ?_⟩,hn⟩
    rw [size,max_le_iff,abs_le,abs_le] at hb
    constructor <;> constructor <;> linarith
  have ha : U ∈ hf.toFinset := hf.mem_toFinset.mpr (hm U (lattice_A ..) hu le_rfl)
  obtain ⟨v,hv,he⟩ := exists_min_image hf.toFinset size ⟨U,ha⟩
  have hh := hf.mem_toFinset.mp hv
  refine ⟨v,hh.1.1,hh.2,fun x hx hn => ?_⟩
  rcases le_total (size x) (size U) with h|h
  · exact he x (hf.mem_toFinset.mpr (hm x hx hn h))
  · exact (he U ha).trans h

end Broadcast.Plane
end
