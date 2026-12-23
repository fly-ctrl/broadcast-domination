import Broadcast.Lossless
/-! Two one-unit contributors instead of a common partner would
have to use a short tail of the same quadrant of the outer shell. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid.Lossless
open Shell
variable {t r k : ℕ} {T : Set Pt} {c p q u v : Pt} {x y : ℤ} {e : Dir} {b : Bool}

theorem empty_arc (hx : 2≤x) (hy : 1≤y) (hk : x+y=(k:ℤ)+1)
    {a d : ℤ} (hf : t+k ≤ a.natAbs+d.natAbs+1)
    (hp : (x-1-a).natAbs+(y-d).natAbs<t)
    (hq : t ≤ (x-a).natAbs+(y-d).natAbs+1) :
    a=x-1 ∧ d=y+t-1 := by omega

theorem outer_arc (hx : 2≤x) (hy : 1≤y) (hk : x+y=(k:ℤ)+1)
    {a d : ℤ} (hf : t+k ≤ a.natAbs+d.natAbs+1)
    (hq : (x-a).natAbs+(y-d).natAbs+1=t) :
    x≤a ∧ y≤d ∧ a+d=x+y+t-1 := by omega

variable (h : Lossless t r k T)
include h

theorem split_pair (hc : c∈T) (hq : dist q c=k+1)
    (hn : ∀ u∈rest t T c q, t≤dist q u+1) :
    ∃ u∈rest t T c q, ∃ v∈rest t T c q, v≠u := by
  have he := h.two_remaining hc hq
  obtain ⟨u,hu⟩ : (rest t T c q).Nonempty := by
    by_contra! hz; rw [hz,sum_empty] at he;omega
  refine ⟨u,hu,?_⟩
  by_contra! hl
  have hh : rest t T c q={u} := by
    ext v
    rw [mem_singleton]
    exact ⟨hl v,fun eq => eq.symm ▸ hu⟩
  rw [hh,sum_singleton] at he
  have := hn u hu
  unfold capped power at he;omega

theorem short_arc (hx : 2≤x) (hy : 1≤y) (hk : x+y=(k:ℤ)+1)
    (hc : c∈T) (hw : loc c e b (x-1) (y+t-1) ∈ T)
    (hu : u∈rest t T c (loc c e b x y)) (hg : t ≤ dist (loc c e b x y) u+1) :
    ∃ j : ℤ, (t:ℤ)+k ≤ 2*j+2 ∧ j<t ∧ u=loc c e b (x+j) (y+t-1-j) := by
  obtain ⟨a,d,rfl⟩ := local_coords c e b u
  obtain ⟨hn,ha,hb⟩ := (in_rest h.enough).mp hu
  have hf := h.far hc ha hn
  rw [loc_norm] at hf
  rw [loc_dist] at hb hg
  obtain ⟨hx',hy',he⟩ := outer_arc hx hy hk hf (by omega)
  have hh := h.far hw ha (by rw [ne_eq,loc_inj];omega)
  rw [loc_dist] at hh
  refine ⟨a-x,?_,?_,?_⟩
  · omega
  · omega
  · rw [loc_inj];omega

theorem extend (hx : 2≤x) (hy : 1≤y) (hk : x+y=(k:ℤ)+1)
    (hc : c∈T) (e : Dir) (b : Bool) :
    ∃ u∈rest t T c (loc c e b x y), dist (loc c e b x y) u+1<t := by
  by_contra! hn
  have hp : dist (loc c e b (x-1) y) c=k := by rw [loc_norm];omega
  obtain ⟨w,hw,_⟩ := h.one_partner hc hp
  obtain ⟨a,d,rfl⟩ := local_coords c e b w
  obtain ⟨hnw,ha,hb⟩ := (in_rest h.enough).mp hw
  have hf := h.far hc ha hnw
  have hg : t ≤ dist (loc c e b x y) (loc c e b a d)+1 := by
    by_contra! hl
    have := hn _ ((in_rest h.enough).mpr ⟨hnw,ha,by omega⟩)
    omega
  rw [loc_norm] at hf
  rw [loc_dist] at hb hg
  obtain ⟨rfl,rfl⟩ := empty_arc hx hy hk hf hb hg
  have hq : dist (loc c e b x y) c=k+1 := by rw [loc_norm];omega
  obtain ⟨u,hu,v,hv,hne⟩ := h.split_pair hc hq hn
  have hsep := h.far ((in_rest h.enough).mp hu).2.1 ((in_rest h.enough).mp hv).2.1 hne
  obtain ⟨i,hi,hi',rfl⟩ := h.short_arc hx hy hk hc ha hu (hn _ hu)
  obtain ⟨j,hj,hj',rfl⟩ := h.short_arc hx hy hk hc ha hv (hn _ hv)
  rw [loc_dist] at hsep
  have := h.shell;omega

end Broadcast.Grid.Lossless
end
