import Broadcast.Rotated

/-! §3, analytic part. A rectangle of width a and height b and its
adjacent square corners use the same four inequalities. -/
open Finset
noncomputable section
namespace Broadcast.Plane

theorem served_two {T : Set Pt} {x P Q : Pt} {t r d e : ℝ}
    (hp : P ∈ T) (hq : Q ∈ T) (hne : P ≠ Q)
    (hd : boxDist x P ≤ d) (he : boxDist x Q ≤ e)
    (h : r ≤ 2*t-d-e) : Served t r T x := by
  classical
  refine ⟨{P,Q}, by simp [hp,hq], ?_⟩
  rw [sum_insert (by simp [hne]),sum_singleton]
  linarith [le_max_left (t-boxDist x P) 0,le_max_left (t-boxDist x Q) 0]

theorem served_four {T : Set Pt} {x P Q U V : Pt} {t r d e f g : ℝ}
    (hp : P ∈ T) (hq : Q ∈ T) (hu : U ∈ T) (hv : V ∈ T)
    (hn : P ≠ Q ∧ P ≠ U ∧ P ≠ V ∧ Q ≠ U ∧ Q ≠ V ∧ U ≠ V)
    (hd : boxDist x P ≤ d) (he : boxDist x Q ≤ e)
    (hf : boxDist x U ≤ f) (hg : boxDist x V ≤ g)
    (h : r ≤ 4*t-d-e-f-g) : Served t r T x := by
  classical
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hn
  refine ⟨{P,Q,U,V}, by simp [hp,hq,hu,hv], ?_⟩
  rw [sum_insert (by simp [h₁,h₂,h₃]), sum_insert (by simp [h₄,h₅]),
      sum_insert (by simp [h₆]),sum_singleton]
  linarith [le_max_left (t-boxDist x P) 0,le_max_left (t-boxDist x Q) 0,
    le_max_left (t-boxDist x U) 0,le_max_left (t-boxDist x V) 0]

namespace Gap

structure Good (t r D a b : ℝ) : Prop where
  hD : D = 2*t-r
  hr : 0 < r
  ht : r ≤ t
  ha : 0 ≤ a
  hb : 0 ≤ b
  hab : a+b ≤ r

variable {t r D a b u v : ℝ}

theorem Good.swap (h : Good t r D a b) : Good t r D b a :=
  ⟨h.hD,h.hr,h.ht,h.hb,h.ha,(add_comm b a).trans_le h.hab⟩

theorem Good.pos (h : Good t r D a b) : 0 < D := by linarith [h.hD,h.hr,h.ht]

abbrev towers (D a b : ℝ) := lattice (D,b) (-a,D)

theorem corner (h : Good t r D a b)
    (h₀ : -v ≤ u) (h₁ : u ≤ v) (h₂ : u ≤ D/2) (h₃ : v ≤ D/2+b)
    (h₄ : D-v ≤ u+a) (h₅ : v-b ≤ u+a) :
    Served t r (towers D a b) (u,v) := by
  have hp := h.pos
  obtain ⟨hD,hr,ht,ha,hb,hab⟩ := h
  apply served_four (d := v) (e := D-u) (f := u+a) (g := D+b-v)
    (lattice_zero _ _) (lattice_A _ _) (lattice_B _ _)
    (lattice_add (lattice_A _ _) (lattice_B _ _))
  · simp only [ne_eq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add]
    repeat' apply And.intro
    all_goals intro he; linarith
  all_goals try rw [boxDist_le]
  all_goals try simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add]
  all_goals (repeat' apply And.intro) <;> linarith

theorem gap (h : Good t r D a b)
    (hu : D/2-a ≤ u ∧ u ≤ D/2) (hv : D/2 ≤ v ∧ v ≤ D/2+b) :
    Served t r (towers D a b) (u,v) := by
  apply corner h <;> linarith [h.ha,h.hb,h.hD,h.ht,h.hab]

theorem north (h : Good t r D a b)
    (hx : |u| ≤ v) (hy : v ≤ D/2) : Served t r (towers D a b) (u,v) := by
  rw [abs_le] at hx
  rcases le_total (D-v) (u+a) with he|he
  · apply corner h <;> linarith [h.hb]
  apply served_two (d := v) (e := D-v) (lattice_zero _ _) (lattice_B _ _)
  · intro hh
    have := congrArg Prod.snd hh
    exact h.pos.ne (by simpa using this)
  · rw [boxDist_le]
    simp only [Prod.fst_zero, Prod.snd_zero]
    constructor <;> constructor <;> linarith
  · rw [boxDist_le]
    constructor <;> constructor <;> dsimp <;> linarith [h.ha]
  · linarith [h.hD]

/-- Undo a clockwise quarter-turn. The roles of a and b swap. -/
theorem turn (h : Served t r (towers D b a) (v,-u)) :
    Served t r (towers D a b) (u,v) := by
  let f := fun p : Pt => (-p.2,p.1)
  have hi : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨w,z⟩
    simp [f]
    tauto
  have hm : ∀ p ∈ towers D b a, f p ∈ towers D a b := by
    intro p hp
    obtain ⟨i,j,rfl⟩ := mem_lattice.mp hp
    apply mem_lattice.mpr
    refine ⟨-j,i,?_⟩
    ext <;> dsimp [f] <;> push_cast <;> ring
  have he : ∀ p, boxDist (f (v,-u)) (f p) = boxDist (v,-u) p := by
    intro p
    dsimp [f, boxDist]
    rw [neg_sub_neg, abs_sub_comm p.2, max_comm]
  simpa [f] using h.map f hi hm he

theorem south (h : Good t r D a b) (hx : |u| ≤ -v) (hy : -v ≤ D/2) :
    Served t r (towers D a b) (u,v) := by
  apply turn
  apply turn
  apply north h
  · simpa using hx
  · exact hy

theorem core (h : Good t r D a b) (hu : |u| ≤ D/2) (hv : |v| ≤ D/2) :
    Served t r (towers D a b) (u,v) := by
  rcases le_total |u| |v| with hxy|hxy
  · rcases le_total 0 v with hv'|hv'
    · rw [abs_of_nonneg hv'] at hxy hv
      exact north h hxy hv
    · rw [abs_of_nonpos hv'] at hxy hv
      exact south h hxy hv
  apply turn
  rcases le_total 0 u with hu'|hu'
  · rw [abs_of_nonneg hu'] at hxy hu
    exact south h.swap (by simpa) (by simpa)
  · rw [abs_of_nonpos hu'] at hxy hu
    exact north h.swap hxy hu

end Gap
end Broadcast.Plane
end
