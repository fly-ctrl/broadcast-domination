import Broadcast.SplitClasses
/-! Section 29. Compare leading terms along arbitrary sequences of
admissible pairs, keeping the residue restriction separate. -/
open Filter Topology
noncomputable section
namespace Broadcast.Grid.Index
open Plane
variable {t r : ℕ}

theorem round_error (h : Range t r) :
    (Test.first t r-3*t ≤ (H₁ t r:ℝ) ∧ (H₁ t r:ℝ) ≤ Test.first t r) ∧
    (Test.second t r-3*t ≤ (H₂ t r:ℝ) ∧ (H₂ t r:ℝ) ≤ Test.second t r) ∧
    (Test.second t r-3*t ≤ (H₃ t r:ℝ) ∧ (H₃ t r:ℝ) ≤ Test.second t r) := by
  have ht : (3:ℤ)≤t := by exact_mod_cast h.lower
  have hc := h.cmin
  have hu : C t r ≤ 4*t := by unfold C;omega
  have lim₂ : 9*(C t r)^2-192*t ≤ 64*H₂ t r ∧ 64*H₂ t r ≤ 9*(C t r)^2 := by
    have hl := lower₂ t r
    have hh := loss₂ t r
    have hx := sq_nonneg (3*N t r-16*d t r)
    rcases even_or_odd t r with he|he <;> rw [he] at hl hh <;>
      constructor <;> linarith only [ht,hc,hu,hl,hh,hx]
  have lim₃ : 9*(C t r)^2-192*t ≤ 64*H₃ t r ∧ 64*H₃ t r ≤ 9*(C t r)^2 := by
    have hq : (3*M t r+e t r-8*J t r)^2 ≤ 4^2 := by
      rw [sq_le_sq,abs_of_nonneg (by decide : (0:ℤ)≤4),abs_le]
      have := roundJ t r;omega
    have hx := sq_nonneg (3*M t r+e t r-8*J t r)
    have hh := loss₃ t r
    rcases even_or_odd t r with he|he <;> rw [he] at hq hh hx <;>
      constructor <;> linarith only [ht,hc,hu,hq,hx,hh]
  have helper (v : ℤ) (hv : 9*(C t r)^2-192*t ≤ 64*v ∧ 64*v ≤ 9*(C t r)^2) :
      Test.second t r-3*t ≤ (v:ℝ) ∧ (v:ℝ) ≤ Test.second t r := by
    have hl : 9*((C t r:ℝ))^2-192*t ≤ 64*(v:ℝ) := by exact_mod_cast hv.1
    have hu : 64*(v:ℝ) ≤ 9*((C t r:ℝ))^2 := by exact_mod_cast hv.2
    unfold Test.second
    unfold C at hl hu
    push_cast at hl hu
    constructor <;> linarith only [hl,hu]
  refine ⟨?_,helper _ lim₂,helper _ lim₃⟩
  have hl : (r:ℝ)^2-2*r-4 ≤ 4*(F r:ℝ) := by exact_mod_cast (F_loss h.hr).1
  have hu : 4*(F r:ℝ) ≤ (r:ℝ)^2 := by exact_mod_cast (F_loss h.hr).2
  have h₁ : (3:ℝ)≤t := by exact_mod_cast ht
  have h₂ : (r:ℝ)≤t := by exact_mod_cast h.ht
  unfold H₁ D Test.first
  push_cast
  constructor <;> linarith only [hl,hu,h₁,h₂]

variable {ι : Type} {l : Filter ι} {T R : ι → ℕ} {u : ℝ}

theorem limit_score (ht : Tendsto T l atTop) (hr : ∀ᶠ i in l, Range (T i) (R i))
    {H : ℕ → ℕ → ℤ} {F : ℝ → ℝ → ℝ} {a : ℝ}
    (hc : Tendsto (fun i => F 1 (R i / (T i:ℝ))) l (𝓝 a))
    (hh : ∀ x y : ℝ, 0<x → F x y/x^2 = F 1 (y/x))
    (he : ∀ t r, Range t r → F t r-3*t ≤ (H t r:ℝ) ∧ (H t r:ℝ) ≤ F t r) :
    Tendsto (fun i => (H (T i) (R i):ℝ)/(T i:ℝ)^2) l (𝓝 a) := by
  have hw : Tendsto (fun i => (3:ℝ)/T i) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
  have hl := hc.sub hw
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hc ?_ ?_
  · filter_upwards [hr] with i hi
    have h₀ : (0:ℝ)<T i := by exact_mod_cast (show 0<T i by have := hi.lower;omega)
    rw [←hh _ _ h₀,show (3:ℝ)/T i=3*T i/(T i:ℝ)^2 by field_simp,←sub_div]
    exact div_le_div_of_nonneg_right (he _ _ hi).1 (sq_nonneg _)
  · filter_upwards [hr] with i hi
    have h₀ : (0:ℝ)<T i := by exact_mod_cast (show 0<T i by have := hi.lower;omega)
    rw [←hh _ _ h₀]
    exact div_le_div_of_nonneg_right (he _ _ hi).2 (sq_nonneg _)


theorem score_limits (ht : Tendsto T l atTop) (hr : ∀ᶠ i in l, Range (T i) (R i))
    (hu : Tendsto (fun i => (R i:ℝ)/T i) l (𝓝 u)) :
    Tendsto (fun i => (H₁ (T i) (R i):ℝ)/(T i:ℝ)^2) l (𝓝 (Test.first 1 u)) ∧
    Tendsto (fun i => (H₂ (T i) (R i):ℝ)/(T i:ℝ)^2) l (𝓝 (Test.second 1 u)) ∧
    Tendsto (fun i => (H₃ (T i) (R i):ℝ)/(T i:ℝ)^2) l (𝓝 (Test.second 1 u)) := by
  have ha : Tendsto (fun i => Test.first 1 ((R i:ℝ)/T i)) l (𝓝 (Test.first 1 u)) :=
    ((tendsto_const_nhds.sub hu).pow 2).add ((hu.pow 2).div_const 4)
  have hb : Tendsto (fun i => Test.second 1 ((R i:ℝ)/T i)) l (𝓝 (Test.second 1 u)) :=
    (((tendsto_const_nhds.sub hu).pow 2).const_mul 9).div_const 64
  have hf : ∀ x y : ℝ, 0<x → Test.first x y/x^2=Test.first 1 (y/x) := by
    intro x y hx
    unfold Test.first;field_simp
  have hg : ∀ x y : ℝ, 0<x → Test.second x y/x^2=Test.second 1 (y/x) := by
    intro x y hx
    unfold Test.second;field_simp
  exact ⟨limit_score ht hr ha hf (fun _ _ h => (round_error h).1),
    limit_score ht hr hb hg (fun _ _ h => (round_error h).2.1),
    limit_score ht hr hb hg (fun _ _ h => (round_error h).2.2)⟩

theorem comparison_range (ht : Tendsto T l atTop) (hr : ∀ᶠ i in l, Range (T i) (R i))
    (hu : Tendsto (fun i => (R i:ℝ)/T i) l (𝓝 u))
    (hs : Test.switch < u) (hh : u ≤ 1) :
    ∀ᶠ i in l, H₁ (T i) (R i) < H₂ (T i) (R i) ∧ H₁ (T i) (R i) < H₃ (T i) (R i) ∧
      (Class (C (T i) (R i)) → Beats (T i) (R i)) := by
  have he : Test.first 1 u < Test.second 1 u := by
    rw [←not_le,(Test.switch_iff (Test.switch_in.1.trans hs) hh).1,div_one]
    exact not_le.mpr hs
  obtain ⟨h₁,h₂,h₃⟩ := score_limits ht hr hu
  filter_upwards [hr,h₁.eventually_lt h₂ he,h₁.eventually_lt h₃ he,
    ht.eventually (eventually_ge_atTop 17)] with i h ha hb hc
  have hp : 0<(T i:ℝ)^2 := by
    have : 0<T i := by omega
    positivity
  have ha' : H₁ (T i) (R i) < H₂ (T i) (R i) := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hp).mp ha
  have hb' : H₁ (T i) (R i) < H₃ (T i) (R i) := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hp).mp hb
  refine ⟨ha',hb',fun hd => exact_H h.lower h.hr h.ht ?_ ?_⟩
  · exact max_lt hb' (win₂ (by have := h.cmin;omega) hd)
  · intro hq;have := (Prod.mk.inj hq).1;omega

end Broadcast.Grid.Index
end
