import Broadcast.Breaks

/-! §10. One integer unit is requested from every rich tower within
D+1. This canonical relation does not require periodic choices. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Shell.Spec
open Grid
variable (a : Spec) {T : Set Pt} {p : Pt} {e : Dir}

theorem reached (hp : p ∈ T)
    (h₁ : a.Reach T p e true a.k 1) (h₂ : a.Reach T p e false a.k 1) :
    2 ≤ a.payment T (ax p e a.k) p := by
  obtain ⟨x,y,hx,hy,hz,hu⟩ := h₁
  obtain ⟨u,v,hu',hv,hz',hw⟩ := h₂
  have hr := a.range
  have ht : a.t = a.k+a.r-1 := rfl
  have hd : a.D = 2*a.k+a.r-2 := rfl
  have hn : loc p e true x y ≠ loc p e false u v := by
    rw [show loc p e false u v = loc p e true u (-v) from loc_neg p e true u v,Ne,loc_inj]
    omega
  have hp₁ : p ≠ loc p e true x y := by rw [Ne,eq_comm,← zero_iff,loc_norm]; omega
  have hp₂ : p ≠ loc p e false u v := by rw [Ne,eq_comm,← zero_iff,loc_norm]; omega
  have he : Grid.dist (ax p e a.k) p = a.k := by rw [ax_norm]; omega
  rw [a.triple hp hu hw hp₁ hp₂ hn he.le (by rw [ax_dist]; omega) (by rw [ax_dist]; omega),
    a.val_rad he.le,he,if_neg (lt_irrefl _)]
  omega

def short (T : Set Pt) (p : Pt) := univ.filter fun e => a.earned T p e < 2

theorem break_exists (hp : p ∈ T) (he : e ∈ a.short T p) :
    ∃ b, a.Broken T p e b := by
  by_contra! hh
  have h : ∀ b, a.Reach T p e b a.k 1 := fun b => not_not.mp (hh b)
  have hm := a.reached hp (h true) (h false)
  have hl := (mem_filter.mp he).2
  unfold earned at hl
  omega

theorem breaks_paid (hp : a.Weak T p) (hc : Covers a.t a.r T) :
    (a.short T p).card * 2 ≤ (a.donors T p).card := by
  let side (d : Dir) := if h : d ∈ a.short T p then (a.break_exists hp.1 h).choose else false
  let U (d : Dir) := a.part T p (quad d (side d))
  have hl : a.Low T p := ⟨hp.1,hp.2.le⟩
  have hb (d : Dir) (h : d ∈ a.short T p) :
      a.Broken T p d (side d) ∧ 2 ≤ (U d).card ∧ ¬ a.Broken T p (perp d (side d)) d.2 := by
    have hh : a.Broken T p d (side d) := by
      simpa only [side,dif_pos h] using (a.break_exists hp.1 h).choose_spec
    have hn : ¬ a.Hit T p d := by
      intro h'
      have := (mem_filter.mp h).2
      have := a.hit_pays hp.1 h'
      have := a.demands
      omega
    exact ⟨hh,a.axis_break hl hc (a.weak_cases hp) hn hh⟩
  have hd : (a.short T p : Set Dir).PairwiseDisjoint U := by
    intro d hd e he hne
    apply disjoint_left.mpr
    intro q hqd hqe
    have hs : quad d (side d) = quad e (side e) :=
      ((mem_filter.mp hqd).2).symm.trans (mem_filter.mp hqe).2
    rcases quad_unique hs with h|⟨h₁,h₂⟩
    · exact hne h.symm
    · have h := (hb e he).1
      rw [h₂,h₁] at h
      exact (hb d hd).2.2 h
  have hs : (a.short T p).biUnion U ⊆ a.donors T p := by
    intro q hq
    obtain ⟨d,_,h⟩ := mem_biUnion.mp hq
    exact (mem_filter.mp h).1
  apply le_trans _ (card_le_card hs)
  rw [card_biUnion hd,← sum_const_nat (s := a.short T p) (f := fun _ => 2) (fun _ _ => rfl)]
  exact sum_le_sum fun d hd => (hb d hd).2.1

theorem short_balance (T : Set Pt) (p : Pt) :
    8 ≤ a.axial T p + (a.short T p).card * 2 := by
  have hs : ∑ _d : Dir, 2 ≤ ∑ d : Dir,
      (a.earned T p d + if a.earned T p d < 2 then 2 else 0) := by
    apply sum_le_sum
    intro d _
    split <;> omega
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,
    show (univ : Finset Dir).card = 4 by decide] at hs
  exact hs

theorem requests (hp : a.Weak T p) (hc : Covers a.t a.r T) :
    8 ≤ a.credit T p + (a.donors T p).card := by
  by_cases hm : a.OnlyA T p
  · exact (a.short_balance T p).trans (Nat.add_le_add (a.axial_le T p) (a.breaks_paid hp hc))
  · unfold OnlyA at hm
    push Not at hm
    obtain ⟨e,h⟩ := hm
    have hr := a.range
    have hw := hp.2
    have he := a.major_pays hp.1 h
    have h₁ := a.major_rest hp.1 h (by omega)
    have hn : opp e ≠ e := by simp [opp,Prod.ext_iff]
    have h₂ := single_le_sum (f := a.earned T p) (by intros; omega)
      (show opp e ∈ univ.erase e from mem_erase.mpr ⟨hn,mem_univ _⟩)
    have hh : opp e ∈ a.short T p := mem_filter.mpr ⟨mem_univ _,by omega⟩
    have hh' := card_pos.mpr (show (a.short T p).Nonempty from ⟨_,hh⟩)
    have := a.breaks_paid hp hc
    omega

end Broadcast.Shell.Spec
end
