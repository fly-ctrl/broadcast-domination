import Broadcast.LongSmall

/-! §11. Vanishing slack excludes all close towers. In the small
case k=2 the payment at the transverse vertex is counted on its
actual axis, so it cannot also be an extra off-axis payment. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Shell
open Grid

theorem opp_ne (e : Dir) : opp e ≠ e := by cases e with | mk i j => cases j <;> simp [opp]
theorem perp_ne (e : Dir) (b : Bool) : perp e b ≠ e := by
  cases e with | mk i j => cases i <;> simp [perp]
theorem perp_ne_opp (e : Dir) (b : Bool) : perp e b ≠ opp e := by
  cases e with | mk i j => cases i <;> simp [perp,opp]
theorem opp_loc (p : Pt) (e : Dir) (b : Bool) (x y : ℤ) :
    loc p (opp e) b x y = loc p e b (-x) y := by
  simp [opp,loc,sg]
  split_ifs <;> simp_all

namespace Spec
variable (a : Spec) {T : Set Pt} {p : Pt} {e : Dir} {b : Bool} {x y : ℤ}

theorem no_rich (hf : a.Perfect T) (p : Pt) : ¬ a.Rich T p := by
  intro h
  have := a.rich_credit h
  have := hf.1 p
  omega

theorem perfection (hf : a.Perfect T) (p : Pt) (c : Bool × Bool)
    (he : 2 ≤ (a.part T p c).card) : False := by
  obtain ⟨q,hq⟩ := card_pos.mp (by omega : 0 < (a.part T p c).card)
  exact a.no_rich hf q (mem_filter.mp (mem_filter.mp hq).1).2

theorem unbroken (hf : a.Perfect T) (hc : Covers a.t a.r T) (hp : p ∈ T)
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hk : x+y = a.k+1)
    (h : a.Quiet T p (loc p e b (x-1) y)) (h' : a.Quiet T p (loc p e b x y)) :
    a.Reach T p e b x y := by
  by_contra hn
  exact a.perfection hf p _ (a.break_pair hp hc hx hy hk h h' hn)

theorem side_paid (hf : a.Perfect T) (hc : Covers a.t a.r T) (hp : p ∈ T)
    (hk : 3 ≤ a.k ∨ a.OnlyA T p) (hd : ¬ a.Hit T p e) : 2 ≤ a.earned T p e := by
  have h : ∀ b, a.Reach T p e b a.k 1 := by
    intro b
    by_contra hn
    exact a.perfection hf p _ (a.axis_break ⟨hp,hf.1 p⟩ hc hk hd (b := b) hn).1
  exact (a.reached hp (h true) (h false)).trans (Nat.le_add_right _ _)

theorem small_B (hp : p ∈ T) (hq : a.B p e b ∈ T) (hk : a.k = 2) :
    a.axial T p + 2 ≤ a.credit T p ∧ 2 ≤ a.earned T p (perp e b) := by
  have hr := a.range
  have hd : a.D = 2*a.k+a.r-2 := rfl
  have ht : a.t = a.k+a.r-1 := rfl
  have hn : p ≠ a.B p e b := by rw [Ne,eq_comm,← zero_iff,farB]; omega
  let v := loc p e b 1 1
  have h₁ : a.tariff a.k (a.t-2) ≤ a.payment T v p :=
    a.payment_at hp hq hn (by unfold v; rw [loc_norm]; omega) (by unfold v B; rw [loc_dist]; omega)
  have h₂ : a.tariff (a.k-1) (a.t-1) ≤ a.payment T (ax p (perp e b) ((a.k:ℤ)-1)) p := by
    apply a.payment_at hp hq hn (by rw [ax_norm]; omega)
    rw [← loc_ax _ _ e.2,loc_swap,B,loc_dist]
    omega
  have hh := a.extra T p {v} (by
    intro z hz d
    rw [mem_singleton] at hz
    subst z
    simp only [ends,mem_insert,mem_singleton,not_or]
    constructor <;> exact not_axis (by decide) (by decide) _ _)
  rw [sum_singleton] at hh
  have := a.rates
  unfold earned
  omega

theorem only_major (hf : a.Perfect T) (hp : p ∈ T) (hm : a.Major T p e)
    {d : Dir} (h : a.Hit T p d) : d = e := by
  by_cases hk : 3 ≤ a.k
  · exact a.major_unique ⟨hp,hf.1 p⟩ hm hk h
  by_contra hn
  have hr := a.range
  have hv := hf.1 p
  have h₁ := a.hit_pays hp h
  have h₂ := a.hit_pays hp (Or.inr hm)
  rcases hm with hc|⟨b,hb⟩
  · have := a.C_pays hp hc
    have := single_le_sum (f := a.earned T p) (by intros; omega)
      (show d ∈ univ.erase e from mem_erase.mpr ⟨hn,mem_univ d⟩)
    omega
  · have he := a.sum_earned (s := {e,d}) T p
    rw [sum_insert (by simp [Ne.symm hn]),sum_singleton] at he
    have hh := a.small_B hp hb (by omega)
    omega

theorem opposite_clear (hf : a.Perfect T) (hp : p ∈ T) (hm : a.Major T p e)
    (hx : (a.k:ℤ)-1 ≤ x) : a.Quiet T p (loc p (opp e) b x 1) := by
  intro q hq hn hd
  have hr := a.range
  have he : a.D = 2*a.k+a.r-2 := rfl
  have ht : a.t = a.k+a.r-1 := rfl
  by_contra! hq'
  obtain ⟨d,h⟩ := a.near_classify ⟨hp,hf.1 p⟩ hq hn hq'
  have hd' : d = e := by
    apply a.only_major hf hp hm
    rcases h with rfl|rfl|⟨c,rfl⟩
    · exact Or.inl hq
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr ⟨c,hq⟩)
  subst d
  rw [opp_loc,symm] at hd
  rcases h with h|h|⟨c,h⟩
  · rw [h,A,ax_dist] at hd; omega
  · rw [h,C,ax_dist] at hd; omega
  · rw [h,B] at hd
    rcases show c = b ∨ c = !b from by cases c <;> cases b <;> decide with rfl|hc
    · rw [loc_dist] at hd; omega
    · rw [hc,loc_neg,loc_dist] at hd; omega

theorem major_free (hf : a.Perfect T) (hc : Covers a.t a.r T) (hp : p ∈ T) :
    a.OnlyA T p := by
  intro e hm
  have hr := a.range
  have hl := hf.1 p
  have hh (b : Bool) : a.Reach T p (opp e) b a.k 1 :=
    a.unbroken hf hc hp (by omega) (by decide) rfl (a.opposite_clear hf hp hm le_rfl)
      (a.opposite_clear hf hp hm (by omega))
  have h₁ : 2 ≤ a.earned T p (opp e) :=
    (a.reached hp (hh true) (hh false)).trans (Nat.le_add_right _ _)
  have h₂ := single_le_sum (f := a.earned T p) (by intros; omega)
    (show opp e ∈ univ.erase e from mem_erase.mpr ⟨opp_ne e,mem_univ _⟩)
  by_cases hk : 3 ≤ a.k
  · have hv := a.major_rest hp hm hk
    have he := a.side_paid hf hc hp (Or.inl hk) (e := perp e true)
      (fun h => perp_ne _ _ (a.only_major hf hp hm h))
    have hu := sum_le_sum_of_subset_of_nonneg (f := a.earned T p)
      (show {opp e,perp e true} ⊆ univ.erase e from by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl <;> simp [opp_ne,perp_ne]) (by intros; omega)
    rw [sum_insert (by simp [Ne.symm (perp_ne_opp e true)]),sum_singleton] at hu
    omega
  have h₃ := a.hit_pays hp (Or.inr hm)
  rcases hm with h|⟨b,h⟩
  · have := a.C_pays hp h; omega
  · have hh' := a.small_B hp h (by omega)
    have he := a.sum_earned (s := {perp e b,opp e,e}) T p
    rw [sum_insert (by simp [perp_ne,perp_ne_opp]),sum_insert (by simp [opp_ne]),sum_singleton] at he
    omega

theorem axial_full (hf : a.Perfect T) (hc : Covers a.t a.r T) (hp : p ∈ T) :
    8 ≤ a.axial T p ∧ ∀ d, a.earned T p d = 2 := by
  have hh (d : Dir) : 2 ≤ a.earned T p d := by
    by_cases hd : a.Hit T p d
    · have := a.hit_pays hp hd
      have := a.demands
      omega
    exact a.side_paid hf hc hp (Or.inr (a.major_free hf hc hp)) hd
  have ht := sum_le_sum (s := univ) (f := fun _ => 2) (g := a.earned T p) (fun d _ => hh d)
  rw [sum_const,smul_eq_mul,show (univ : Finset Dir).card = 4 by decide] at ht
  refine ⟨ht,?_⟩
  intro d
  apply le_antisymm _ (hh d)
  have hu := sum_le_sum (s := univ.erase d) (f := fun _ => 2) (g := a.earned T p) (fun i _ => hh i)
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),show (univ : Finset Dir).card = 4 by decide] at hu
  have he := (a.axial_le T p).trans (hf.1 p)
  rw [axial,← add_sum_erase _ _ (mem_univ d)] at he
  omega

theorem far_apart (hf : a.Perfect T) (hc : Covers a.t a.r T) (hp : p ∈ T)
    {q : Pt} (hq : q ∈ T) (hn : p ≠ q) : a.D ≤ Grid.dist q p := by
  by_contra! he
  obtain ⟨d,hd⟩ := a.near_classify ⟨hp,hf.1 p⟩ hq hn he
  have hh : a.Hit T p d := by
    rcases hd with rfl|rfl|⟨c,rfl⟩
    · exact Or.inl hq
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr ⟨c,hq⟩)
  have h := a.hit_pays hp hh
  rw [(a.axial_full hf hc hp).2 d] at h
  have := a.demands
  omega

theorem free_interior (hf : a.Perfect T) (hc : Covers a.t a.r T) (hp : p ∈ T)
    (hx : 0 < x) (hy : 0 < y) : a.payment T (loc p e b x y) p = 0 := by
  have h := a.extra T p {loc p e b x y} (by
    intro z hz d
    rw [mem_singleton] at hz
    subst z
    simp only [ends,mem_insert,mem_singleton,not_or]
    constructor <;> exact not_axis hx hy _ _)
  rw [sum_singleton] at h
  have := (a.axial_full hf hc hp).1
  have := hf.1 p
  omega

end Spec
end Broadcast.Shell
end
