import Broadcast.Single
/-! The two equality classes are distinct, even at the transition. -/
open scoped ENNReal
noncomputable section
namespace Broadcast.Plane
open Test
variable {t r : ℝ} {T : Set Pt}

theorem first_short (hr : 0 < r) (ht : r ≤ t) {v : Pt} (hv : v ∈ shape₁ t r)
    (hn : v ≠ 0) : 2*t-r ≤ size v := by
  obtain ⟨i,j,rfl⟩ := mem_vec.mp (show v ∈ lattice (2*t-r,r/2) (-(r/2),2*t-r) from hv)
  have h₀ : 0 < 2*t-r := by linarith
  have hs : (1 ≤ (i:ℝ) ∧ (j:ℝ) ≤ 0) ∨ ((i:ℝ) ≤ -1 ∧ 0 ≤ (j:ℝ)) ∨
      (0 ≤ (i:ℝ) ∧ 1 ≤ (j:ℝ)) ∨ ((i:ℝ) ≤ 0 ∧ (j:ℝ) ≤ -1) := by
    have he : ¬ (i = 0 ∧ j=0) := by rintro ⟨rfl,rfl⟩; simp [vec] at hn
    norm_cast
    omega
  rw [size,le_max_iff,le_abs,le_abs]
  dsimp [vec]
  rcases hs with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · left; left; nlinarith
  · left; right; nlinarith
  · right; left; nlinarith
  · right; right; nlinarith

theorem first_separation (hr : 0 < r) (ht : r ≤ t) (h : Orbit T (shape₁ t r))
    {x y : Pt} (hx : x ∈ T) (hy : y ∈ T) (he : x ≠ y) : 2*t-r ≤ size (uv (x-y)) := by
  obtain ⟨p,s,rfl⟩ := h
  obtain ⟨_,⟨_,⟨a,ha,rfl⟩,rfl⟩,rfl⟩ := hx
  obtain ⟨_,⟨_,⟨b,hb,rfl⟩,rfl⟩,rfl⟩ := hy
  have hn : a-b ≠ 0 := fun hz => he (by rw [sub_eq_zero.mp hz])
  have hm : a-b ∈ shape₁ t r := lattice_add ha (lattice_neg hb)
  have hs := first_short hr ht hm hn
  rw [add_sub_add_left_eq_sub,map_sub,uv_xy,uv_xy]
  simpa only [size,Prod.fst_sub,Prod.snd_sub,boxDist,s.dist_eq] using
    (show 2*t-r ≤ boxDist (s.act a) (s.act b) by rw [s.dist_eq]; exact hs)

theorem distinct_E (hr : 0 < r) (ht : r ≤ t) (T : Set Pt) :
    ¬ (Orbit T (shape₁ t r) ∧ Orbit T (shape₂ t r)) := by
  rintro ⟨h,p,s,rfl⟩
  let A : Pt := (5*(4*t-r)/16,2*(4*t-r)/16)
  have hc : 0 < 4*t-r := by linarith
  have hn : A ≠ 0 := fun e => by have hh := congrArg Prod.fst e; dsimp [A] at hh; linarith
  have hx : p+xy (s.act A) ∈ shift p (xy '' (s.act '' shape₂ t r)) :=
    ⟨_,⟨_,⟨A,lattice_A ..,rfl⟩,rfl⟩,rfl⟩
  have hy : p+xy (s.act 0) ∈ shift p (xy '' (s.act '' shape₂ t r)) :=
    ⟨_,⟨_,⟨0,lattice_zero ..,rfl⟩,rfl⟩,rfl⟩
  have hh := first_separation hr ht h hx hy
    (fun e => hn (s.inj (xy_inj (add_left_cancel e))))
  rw [add_sub_add_left_eq_sub,map_sub,uv_xy,uv_xy,s.zero,sub_zero,size_act,
    size_normal (by linarith : 0 ≤ 2*(4*t-r)/16) (by linarith)] at hh
  linarith

theorem exact_E (hr : 0 < r) (ht : r ≤ t) :
    deltaLat t r = ENNReal.ofReal (2/max ((2*t-r)^2+r^2/4) (9*(4*t-r)^2/64)) :=
  Test.value hr ht

theorem classify_E (hr : 0 < r) (ht : r ≤ t) (T : Set Pt) :
    Single T ∧ Covers t r T ∧ density T = deltaLat t r ↔
      (r/t ≤ (92-16*Real.sqrt 2)/71 ∧ Orbit T (shape₁ t r)) ∨
      ((92-16*Real.sqrt 2)/71 ≤ r/t ∧ Orbit T (shape₂ t r)) := by
  have he := switch_iff hr ht
  rw [Test.value hr ht,← show second t r ≤ first t r ↔ r/t ≤ (92-16*Real.sqrt 2)/71 from he.1,
    ← show first t r ≤ second t r ↔ (92-16*Real.sqrt 2)/71 ≤ r/t from he.2.1]
  exact ⟨fun ⟨hs,hc,hd⟩ => equality_case hr ht hs hc hd,Matches.enough hr ht⟩

theorem lattice_diagonal : deltaLat 1 1 = ENNReal.ofReal (128/81) := by
  rw [exact_E (by norm_num : (0:ℝ)<1) le_rfl]
  norm_num [max_def]

end Broadcast.Plane
end
