import Broadcast.Quiet

/-! §10. The shell k predecessors require a tower on shell D.
A broken outer test requires two new towers on shell D+1. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Shell.Spec
open Grid
variable (a : Spec) {p : Pt} {T : Set Pt} {e : Dir} {b : Bool} {x y : ℤ}

def Reach (T : Set Pt) (p : Pt) (e : Dir) (b : Bool) (x y : ℤ) :=
  ∃ u v : ℤ, x ≤ u ∧ y ≤ v ∧ u+v = a.D ∧ loc p e b u v ∈ T

theorem other_mass (hp : p ∈ T) (hc : Covers a.t a.r T) {q : Pt}
    (hq : Grid.dist q p < a.t) :
    a.r ≤ a.val q p + ∑ u ∈ (a.active T q).erase p, a.val q u := by
  rw [add_sum_erase _ _ (a.mem_active.mpr ⟨hq,hp⟩)]
  exact a.enough hc q

theorem extension (hp : p ∈ T) (hc : Covers a.t a.r T)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hk : x+y = a.k)
    (h : a.Quiet T p (loc p e b x y)) : a.Reach T p e b x y := by
  let q := loc p e b x y
  have hn : Grid.dist q p = a.k := by rw [loc_norm]; omega
  have hv : a.val q p < a.r := by
    unfold val capped power t
    have := a.demands
    omega
  have hh := a.other_mass hp hc (hn.trans_lt a.parameters.2.1)
  obtain ⟨z,hz,_⟩ := exists_ne_zero_of_sum_ne_zero
    (by omega : (∑ u ∈ (a.active T q).erase p, a.val q u) ≠ 0)
  obtain ⟨u,v,rfl⟩ := local_coords p e b z
  obtain ⟨hne,hm⟩ := mem_erase.mp hz
  obtain ⟨ht,hm'⟩ := a.mem_active.mp hm
  have hd := h _ hm' (Ne.symm hne) ht
  rw [loc_norm] at hd
  rw [loc_dist] at ht
  have := a.range
  have he : a.D = 2*a.k+a.r-2 := rfl
  unfold t at ht
  exact ⟨u,v,by omega,by omega,by omega,hm'⟩

theorem forced (hp : p ∈ T) (hc : Covers a.t a.r T)
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hk : x+y = a.k+1)
    (h : a.Quiet T p (loc p e b (x-1) y)) (hn : ¬ a.Reach T p e b x y) :
    loc p e b (x-1) (a.D+1-x) ∈ T := by
  obtain ⟨u,v,h₁,h₂,h₃,h₄⟩ := a.extension hp hc (by omega) hy (by omega) h
  have hh : u < x := lt_of_not_ge (fun hx => hn ⟨u,v,hx,h₂,h₃,h₄⟩)
  rwa [show x-1 = u by omega,show (a.D:ℤ)+1-x = v by omega]

theorem outer (hx : 1 ≤ x) (hy : 1 ≤ y) (hk : x+y = a.k+1)
    (h : a.Quiet T p (loc p e b x y)) (hn : ¬ a.Reach T p e b x y)
    {q : Pt} (hq : q ∈ (a.active T (loc p e b x y)).erase p) :
    a.val (loc p e b x y) q ≤ 1 ∧
    ∃ j : ℤ, 0 ≤ j ∧ j ≤ (a.t:ℤ)-1 ∧ loc p e b (x+j) (y+(a.t:ℤ)-1-j) = q := by
  obtain ⟨u,v,rfl⟩ := local_coords p e b q
  obtain ⟨hne,hm⟩ := mem_erase.mp hq
  obtain ⟨ht,hm'⟩ := a.mem_active.mp hm
  have hd := h _ hm' (Ne.symm hne) ht
  rw [loc_norm] at hd
  rw [loc_dist] at ht
  have he : a.D = 2*a.k+a.r-2 := rfl
  have ht' : a.t = a.k+a.r-1 := rfl
  have hr := a.range
  have hu : x ≤ u := by omega
  have hv : y ≤ v := by omega
  have hh : u+v ≠ a.D := fun heq => hn ⟨u,v,hu,hv,heq,hm'⟩
  constructor
  · unfold val capped power
    rw [loc_dist]
    omega
  · exact ⟨u-x,by omega,by omega,loc_inj.mpr ⟨by omega,by omega⟩⟩

theorem two_suppliers (hp : p ∈ T) (hc : Covers a.t a.r T)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hk : x+y = a.k+1)
    (h : a.Quiet T p (loc p e b x y)) (hn : ¬ a.Reach T p e b x y) :
    ∃ i j : ℤ, 0 ≤ i ∧ i < j ∧ j ≤ (a.t:ℤ)-1 ∧
    loc p e b (x+i) (y+(a.t:ℤ)-1-i) ∈ T ∧ loc p e b (x+j) (y+(a.t:ℤ)-1-j) ∈ T := by
  let q := loc p e b x y
  let R := (a.active T q).erase p
  have hr := a.range
  have ht : a.t = a.k+a.r-1 := rfl
  have hd : Grid.dist q p = a.k+1 := by rw [loc_norm]; omega
  have hv : a.val q p = a.r-2 := by unfold val capped power; omega
  have hm := a.other_mass hp hc (show Grid.dist q p < a.t by omega)
  have hh : ∑ u ∈ R, a.val q u ≤ R.card := by
    apply sum_le_card_nsmul _ _ 1 (fun u hu => (a.outer hx hy hk h hn hu).1) |>.trans
    simp [R,q]
  have hs : 1 < R.card := by unfold R at *; omega
  obtain ⟨u,hu,v,hv',huv⟩ := one_lt_card.mp hs
  obtain ⟨i,h₁,h₂,hi⟩ := (a.outer hx hy hk h hn hu).2
  obtain ⟨j,h₃,h₄,hj⟩ := (a.outer hx hy hk h hn hv').2
  have ht₁ := (a.mem_active.mp (mem_erase.mp hu).2).2
  have ht₂ := (a.mem_active.mp (mem_erase.mp hv').2).2
  have hne : i ≠ j := fun he => huv (by rw [← hi,← hj,he])
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact ⟨i,j,h₁,hlt,h₄,hi.symm ▸ ht₁,hj.symm ▸ ht₂⟩
  · exact ⟨j,i,h₃,hlt,h₂,hj.symm ▸ ht₂,hi.symm ▸ ht₁⟩

end Broadcast.Shell.Spec
end
