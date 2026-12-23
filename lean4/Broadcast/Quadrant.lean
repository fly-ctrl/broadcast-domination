import Broadcast.Pristine
/-! Consecutive shell edges meet at a vertex with no spare payment.
This makes their extending tower unique and propagates it along an
entire quadrant. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Shell.Spec
open Grid
variable (a : Spec) {T : Set Pt} {p : Pt} {e : Dir} {b : Bool}
variable {x y u v i j : ℤ}

theorem edge (hf : a.Perfect T) (hc : Covers a.t a.r T) (hp : p ∈ T)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hk : x+y = a.k+1) : a.Reach T p e b x y := by
  have he (z : Pt) : a.Quiet T p z := fun _ hq hn _ => a.far_apart hf hc hp hq hn
  by_cases hh : 2 ≤ x
  · exact a.unbroken hf hc hp hh hy hk (he _) (he _)
  have := a.k_ge
  obtain ⟨u,v,hu,hv,huv,ht⟩ := a.unbroken hf hc hp (e := perp e b) (b := e.2)
    (by omega : 2 ≤ y) hx (by omega) (he _) (he _)
  exact ⟨v,u,hv,hu,by omega,by rwa [loc_swap] at ht⟩

theorem extend_unique (hf : a.Perfect T) (hc : Covers a.t a.r T) (hp : p ∈ T)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hk : x+y = a.k)
    (hu : x ≤ u) (hv : y ≤ v) (hd : u+v = a.D) (hq : loc p e b u v ∈ T)
    (hi : x ≤ i) (hj : y ≤ j) (hd' : i+j = a.D) (hz : loc p e b i j ∈ T) :
    u = i ∧ v = j := by
  have hr := a.range
  have he : a.D = 2*a.k+a.r-2 := rfl
  have ht : a.t = a.k+a.r-1 := rfl
  rw [← loc_inj (p := p) (e := e) (b := b)]
  by_contra hn
  have hh : Grid.dist (loc p e b x y) p = a.k := by rw [loc_norm]; omega
  have ha := a.triple hp hq hz
    (by rw [Ne,eq_comm,← zero_iff,loc_norm]; omega)
    (by rw [Ne,eq_comm,← zero_iff,loc_norm]; omega)
    hn hh.le (by rw [loc_dist]; omega) (by rw [loc_dist]; omega)
  rw [a.val_rad hh.le,hh,if_neg (lt_irrefl _),a.free_interior hf hc hp hx hy] at ha
  omega

theorem quadrant (hf : a.Perfect T) (hc : Covers a.t a.r T) (hp : p ∈ T) (e : Dir) (b : Bool) :
    a.Reach T p e b a.k a.k := by
  have := a.k_ge
  obtain ⟨u,v,hu,hv,hd,hq⟩ := a.edge hf hc hp (e := e) (b := b)
    (by omega : (1:ℤ) ≤ a.k) (by decide : (1:ℤ) ≤ 1) rfl
  have hl (n : ℕ) (hn : n < a.k) : (n:ℤ)+1 ≤ v := by
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      specialize ih (by omega)
      obtain ⟨i,j,hi,hj,hd',hz⟩ := a.edge hf hc hp (e := e) (b := b)
        (by omega : (1:ℤ) ≤ (a.k:ℤ)-n-1) (by omega : (1:ℤ) ≤ (n:ℤ)+2) (by omega)
      have he := a.extend_unique hf hc hp (by omega : (1:ℤ) ≤ (a.k:ℤ)-n-1)
        (by omega : (1:ℤ) ≤ (n:ℤ)+1) (by omega) (by omega) ih hd hq hi (by omega) hd' hz
      omega
  have := hl (a.k-1) (by omega)
  exact ⟨u,v,hu,by omega,hd,hq⟩

theorem outer_four (hf : a.Perfect T) (hc : Covers a.t a.r T) (hp : p ∈ T)
    {q : Pt} (hr : a.r = 4) (hz : Grid.dist q p = a.k + 1) : a.total T q = 4 := by
  have h (u : Pt) (hu : u ∈ T) : a.k < Grid.dist q u := by
    by_cases hn : p = u
    · subst u; omega
    have he := a.far_apart hf hc hp hu hn
    have ht := triangle u p q
    rw [symm u q] at ht
    unfold D at he
    omega
  have hs : a.spent T q = 0 := by
    apply sum_eq_zero
    intro u hu
    exact a.payment_zero (by rintro ⟨hh,hu'⟩; exact (h u hu').not_ge hh)
  have := hf.2 q
  omega

theorem no_two (hf : a.Perfect T) (hc : Covers a.t a.r T) (hp : p ∈ T)
    (hu : (a.k:ℤ) < u) (hv : (a.k:ℤ) ≤ v) (hd : u+v = a.D) (hq : loc p e true u v ∈ T)
    (hi : (a.k:ℤ) < i) (hj : (a.k:ℤ) ≤ j) (hd' : i+j = a.D) (hz : loc p e false i j ∈ T) :
    False := by
  have hr := a.range
  have he : a.D = 2*a.k+a.r-2 := rfl
  have ht : a.t = a.k+a.r-1 := rfl
  have hl : Grid.dist (loc p e false i j) (loc p e true u v) =
      (i-u).natAbs+(-j-v).natAbs := by
    rw [show loc p e false i j = loc p e true i (-j) from loc_neg p e true i j,loc_dist]
  have hn : loc p e true u v ≠ loc p e false i j := by rw [Ne,eq_comm,← zero_iff,hl]; omega
  have hh := a.far_apart hf hc hq hz hn
  have hr' : a.r = 4 := by omega
  let x := ax p e ((a.k:ℤ)+1)
  have hx : Grid.dist x p = a.k+1 := by rw [ax_norm]; omega
  have hu' : Grid.dist x (loc p e true u v) = a.k+1 := by rw [ax_dist]; omega
  have hi' : Grid.dist x (loc p e false i j) = a.k+1 := by rw [ax_dist]; omega
  have ho := a.outer_four hf hc hp hr' hx
  have hs : ({p,loc p e true u v,loc p e false i j} : Finset Pt) ⊆ a.active T x := by
    intro z hz'
    simp only [mem_insert,mem_singleton] at hz'
    rcases hz' with rfl|rfl|rfl
    · exact a.mem_active.mpr ⟨by omega,hp⟩
    · exact a.mem_active.mpr ⟨by omega,hq⟩
    · exact a.mem_active.mpr ⟨by omega,hz⟩
  have h₁ : p ≠ loc p e true u v := by rw [Ne,eq_comm,← zero_iff,loc_norm]; omega
  have h₂ : p ≠ loc p e false i j := by rw [Ne,eq_comm,← zero_iff,loc_norm]; omega
  have hh' := sum_le_sum_of_subset_of_nonneg (f := a.val x) hs (by intros; omega)
  rw [sum_insert (by simp [h₁,h₂]),sum_insert (by simp [hn]),sum_singleton,← total,ho] at hh'
  unfold val capped power at hh'
  omega

end Broadcast.Shell.Spec
end
