import Broadcast.Axes

/-! Close offsets B,C. Keep all axial payments in the other directions. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Shell.Spec
open Grid
variable (a : Spec) {T : Set Pt} {p : Pt} {e : Dir}

theorem C_pays (hp : p ∈ T) (hq : a.C p e ∈ T) :
    2*a.r + ∑ d ∈ univ.erase e, a.earned T p d ≤ a.credit T p := by
  have hr := a.range
  have hd : a.D = 2*a.k+a.r-2 := rfl
  have ht : a.t = a.k+a.r-1 := rfl
  have hn : p ≠ a.C p e := by rw [Ne,eq_comm,← zero_iff,farC]; omega
  have h₁ : a.tariff a.k (a.t-2) ≤ a.payment T (ax p e a.k) p :=
    a.payment_at hp hq hn (by rw [ax_norm]; omega) (by unfold C ax; rw [loc_dist]; omega)
  have h₂ : a.tariff (a.k-1) (a.t-2) ≤ a.payment T (ax p e ((a.k:ℤ)-1)) p :=
    a.payment_at hp hq hn (by rw [ax_norm]; omega) (by unfold C ax; rw [loc_dist]; omega)
  have h₃ : a.tariff (a.k-2) (a.t-1) ≤ a.payment T (ax p e ((a.k:ℤ)-2)) p :=
    a.payment_at hp hq hn (by rw [ax_norm]; omega) (by unfold C ax; rw [loc_dist]; omega)
  have hh := a.extra T p {ax p e ((a.k:ℤ)-2)} (by
    intro x hx d
    rw [mem_singleton] at hx
    subst x
    simp only [ends,mem_insert,mem_singleton]
    rintro (h|h) <;> have h' := congrArg (fun x => Grid.dist x p) h <;>
      simp only [ax_norm] at h' <;> omega)
  rw [sum_singleton,axial,← add_sum_erase _ _ (mem_univ e)] at hh
  obtain ⟨h₄,h₅,_,_,h₆,_⟩ := a.rates
  have he : 2*a.r ≤ a.earned T p e + a.payment T (ax p e ((a.k:ℤ)-2)) p := by
    unfold earned
    omega
  omega

theorem B_pays (hp : p ∈ T) {b : Bool} (hq : a.B p e b ∈ T) (hk : 3 ≤ a.k) :
    2*a.r + ∑ d ∈ univ.erase e, a.earned T p d ≤ a.credit T p := by
  have hr := a.range
  have hd : a.D = 2*a.k+a.r-2 := rfl
  have ht : a.t = a.k+a.r-1 := rfl
  have hn : p ≠ a.B p e b := by rw [Ne,eq_comm,← zero_iff,farB]; omega
  let x := loc p e b ((a.k:ℤ)-1) 1
  let y := loc p e b ((a.k:ℤ)-2) 1
  have hxy : x ≠ y := by rw [Ne,loc_inj]; omega
  have h₁ : a.tariff a.k (a.t-2) ≤ a.payment T x p :=
    a.payment_at hp hq hn (by unfold x; rw [loc_norm]; omega) (by unfold x B; rw [loc_dist]; omega)
  have h₂ : a.tariff (a.k-1) (a.t-1) ≤ a.payment T y p :=
    a.payment_at hp hq hn (by unfold y; rw [loc_norm]; omega) (by unfold y B; rw [loc_dist]; omega)
  have hh := a.extra T p {x,y} (by
    intro z hz d
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    all_goals
      simp only [ends,mem_insert,mem_singleton,not_or]
      constructor <;> exact not_axis (by omega) (by decide) _ _)
  rw [sum_insert (by simp [hxy]),sum_singleton,axial,← add_sum_erase _ _ (mem_univ e)] at hh
  obtain ⟨h₄,_,_,h₅,_,_⟩ := a.rates
  have he := a.hit_pays hp (e := e) (Or.inr (Or.inr ⟨b,hq⟩))
  omega

theorem B_alone (hp : p ∈ T) {b : Bool} (hq : a.B p e b ∈ T) :
    2*a.r ≤ a.credit T p := by
  have hd : a.D = 2*a.k+a.r-2 := rfl
  have ht : a.t = a.k+a.r-1 := rfl
  have hr := a.range
  have h : Towards T p e b (a.D-2) 1 := by
    have hn : p ≠ a.B p e b := by rw [Ne,eq_comm,← zero_iff,farB]; omega
    unfold B at hn hq
    rw [← show ((a.D-2:ℕ):ℤ) = (a.D:ℤ)-2 by omega] at hq hn
    exact ⟨hp,hq,hn,by omega⟩
  have h₁ := a.path_many (j := a.k) (l := a.t-2) h le_rfl (by omega) (by omega) (by omega)
  have h₂ := a.path_many (j := a.k-1) (l := a.t-1) h le_rfl (by omega) (by omega) (by omega)
  obtain ⟨h₄,_,_,h₅,_,_⟩ := a.rates
  have := a.last_three T p
  omega

theorem major_pays (hp : p ∈ T) (hm : a.Major T p e) :
    2*a.r ≤ a.credit T p := by
  rcases hm with h|⟨b,h⟩
  · have := a.C_pays hp h
    omega
  · exact a.B_alone hp h

theorem major_rest (hp : p ∈ T) (h : a.Major T p e) (hk : 3 ≤ a.k) :
    2*a.r + ∑ d ∈ univ.erase e, a.earned T p d ≤ a.credit T p := by
  rcases h with h|⟨b,h⟩
  · exact a.C_pays hp h
  · exact a.B_pays hp h hk

theorem major_unique (hp : a.Low T p) (hm : a.Major T p e) (hk : 3 ≤ a.k)
    {d : Dir} (h : a.Hit T p d) : d = e := by
  by_contra hn
  have h₁ := a.hit_pays hp.1 h
  have h₂ := a.major_rest hp.1 hm hk
  have h₃ := single_le_sum (f := a.earned T p) (by intros; omega)
    (show d ∈ univ.erase e from mem_erase.mpr ⟨hn,mem_univ d⟩)
  have := a.demands
  have := hp.2
  omega

theorem low_separation (hp : a.Low T p) {q : Pt} (hq : q ∈ T) (hn : p ≠ q) :
    a.D-2 ≤ Grid.dist q p := by
  by_cases hd : Grid.dist q p < a.D
  · obtain ⟨e,h|h|⟨b,h⟩⟩ := a.near_classify hp hq hn hd
    · rw [h,farA]; omega
    · rw [h,farC]
    · rw [h,farB]; omega
  · omega

theorem weak_separation (hp : a.Weak T p) {q : Pt} (hq : q ∈ T) (hn : p ≠ q) :
    2*a.k-1 + 2*(a.r-3) ≤ Grid.dist q p := by
  have hl : a.Low T p := ⟨hp.1,hp.2.le⟩
  have hr := a.range
  have he : a.D = 2*a.k+a.r-2 := rfl
  by_cases hd : Grid.dist q p < a.D
  · obtain ⟨e,h|h|⟨b,h⟩⟩ := a.near_classify hl hq hn hd
    · rw [h,farA]; omega
    · have hm := a.C_pays hp.1 (show a.C p e ∈ T from h ▸ hq)
      have := hp.2
      rw [h,farC]; omega
    · rw [h,farB]; omega
  · omega

end Broadcast.Shell.Spec
end
