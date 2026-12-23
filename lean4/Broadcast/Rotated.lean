import Broadcast.Plane

/-! §3. The two coordinate changes, signals, and finite witnesses for
a single receiver, with injective transport of witnesses. -/
open Finset
noncomputable section
namespace Broadcast.Plane

def uv := mat (1,1) (1,-1)
def xy := mat (1/2,1/2) (1/2,-1/2)

theorem uv_apply (p : Pt) : uv p = (p.1+p.2,p.1-p.2) := by
  simp [uv, mat_apply, sub_eq_add_neg]

theorem xy_apply (p : Pt) : xy p = ((p.1+p.2)/2,(p.1-p.2)/2) := by
  rw [xy, mat_apply]
  ext <;> dsimp <;> ring

@[simp] theorem uv_xy (p : Pt) : uv (xy p) = p := by
  rw [uv_apply, xy_apply]
  ext <;> dsimp <;> ring

@[simp] theorem xy_uv (p : Pt) : xy (uv p) = p := by
  rw [xy_apply, uv_apply]
  ext <;> dsimp <;> ring

theorem uv_inj : Function.Injective uv := Function.LeftInverse.injective xy_uv
theorem xy_inj : Function.Injective xy := Function.LeftInverse.injective uv_xy

theorem xy_mat (A B z : Pt) : xy (mat A B z) = mat (xy A) (xy B) z := by
  simp only [mat_apply, xy_apply]
  ext <;> dsimp <;> ring

theorem xy_lattice {A B p : Pt} (h : p ∈ lattice A B) : xy p ∈ lattice (xy A) (xy B) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i, (xy_mat _ _ _).symm⟩

theorem xy_det (A B : Pt) : det (xy A) (xy B) = -(det A B)/2 := by
  simp only [det, xy_apply]
  ring

def boxDist (p q : Pt) : ℝ := max |p.1-q.1| |p.2-q.2|

theorem boxDist_le {p q : Pt} {d : ℝ} :
    boxDist p q ≤ d ↔ (-d ≤ p.1-q.1 ∧ p.1-q.1 ≤ d) ∧
      (-d ≤ p.2-q.2 ∧ p.2-q.2 ≤ d) := by
  rw [boxDist,max_le_iff,abs_le,abs_le]

theorem dist_uv (p q : Pt) : boxDist (uv p) (uv q) = dist p q := by
  rw [boxDist,uv_apply,uv_apply,dist]
  dsimp
  rw [show p.1+p.2-(q.1+q.2) = (p.1-q.1)+(p.2-q.2) by ring,
      show p.1-p.2-(q.1-q.2) = (p.1-q.1)-(p.2-q.2) by ring]
  generalize p.1-q.1 = x
  generalize p.2-q.2 = y
  refine le_antisymm (max_le (abs_add_le _ _) (abs_sub _ _)) ?_
  have ha := le_max_left |x+y| |x-y|
  have hb := le_max_right |x+y| |x-y|
  rw [abs_le] at ha hb
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]; linarith
  · rw [abs_of_nonneg hx, abs_of_nonpos hy]; linarith
  · rw [abs_of_nonpos hx, abs_of_nonneg hy]; linarith
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]; linarith

def Served (t r : ℝ) (T : Set Pt) (x : Pt) : Prop :=
  ∃ s : Finset Pt, (∀ p ∈ s, p ∈ T) ∧ r ≤ ∑ p ∈ s, max (t - boxDist x p) 0

theorem covers_of_served {A B : Pt} {t r : ℝ} (h : ∀ x, Served t r (lattice A B) x) :
    Covers t r (lattice (xy A) (xy B)) := by
  intro p
  obtain ⟨s,hs,hr⟩ := h (uv p)
  refine ⟨s.image xy, ?_, ?_⟩
  · intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact xy_lattice (hs _ hq)
  · rw [sum_image xy_inj.injOn]
    refine hr.trans_eq (sum_congr rfl fun q _ => ?_)
    rw [power, ← dist_uv, uv_xy]

theorem Served.map {t r : ℝ} {T U : Set Pt} {x : Pt} (hs : Served t r T x)
    (f : Pt → Pt) (hi : Function.Injective f)
    (hm : ∀ p ∈ T, f p ∈ U) (hd : ∀ p, boxDist (f x) (f p) = boxDist x p) :
    Served t r U (f x) := by
  classical
  obtain ⟨s,h,hr⟩ := hs
  refine ⟨s.image f, ?_, ?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact hm _ (h _ hq)
  · rwa [sum_image hi.injOn, show (fun p => max (t-boxDist (f x) (f p)) 0) =
      (fun p => max (t-boxDist x p) 0) from funext fun p => by rw [hd]]

theorem lattice_add {A B p q : Pt} (hp : p ∈ lattice A B) (hq : q ∈ lattice A B) :
    p+q ∈ lattice A B := by
  obtain ⟨i,rfl⟩ := hp
  obtain ⟨j,rfl⟩ := hq
  exact ⟨i+j,by rw [← map_add]; simp [embed]⟩

theorem lattice_neg {A B p : Pt} (hp : p ∈ lattice A B) : -p ∈ lattice A B := by
  obtain ⟨i,rfl⟩ := hp
  exact ⟨-i,by rw [← map_neg]; simp [embed]⟩

theorem lattice_zero (A B : Pt) : (0 : Pt) ∈ lattice A B :=
  ⟨0,by simp [embed, mat_apply]⟩
theorem lattice_A (A B : Pt) : A ∈ lattice A B :=
  ⟨(1,0),by simp [embed,mat_apply]⟩
theorem lattice_B (A B : Pt) : B ∈ lattice A B :=
  ⟨(0,1),by simp [embed,mat_apply]⟩

theorem Served.shift {A B p x : Pt} {t r : ℝ}
    (h : Served t r (lattice A B) x) (hp : p ∈ lattice A B) :
    Served t r (lattice A B) (p+x) :=
  h.map (p+·) (fun _ _ he => add_left_cancel he) (fun _ hq => lattice_add hp hq)
    (fun q => by simp [boxDist])

end Broadcast.Plane
end
