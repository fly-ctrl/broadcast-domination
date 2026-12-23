import Broadcast.Periods
import Broadcast.GridGap

/-! Explicit integer lattice cosets, their planar interpretation,
and transport of covers and densities under isometries of the grid. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid

def coset (p u v : Pt) : Set Pt := {q | ∃ i j : ℤ, p + i • u + j • v = q}

theorem mem_coset {p u v q : Pt} : q ∈ coset p u v ↔ ∃ i j : ℤ, p + i • u + j • v = q := Iff.rfl

theorem coset_periods (p u v : Pt) :
    IsPeriod (coset p u v) u ∧ IsPeriod (coset p u v) v := by
  constructor
  · intro q
    constructor
    · rintro ⟨i,j,h⟩
      refine ⟨i-1,j,?_⟩
      rw [sub_smul,one_smul,← add_right_cancel_iff (a := u),← h]
      abel
    · rintro ⟨i,j,rfl⟩
      exact ⟨i+1,j,by rw [add_smul,one_smul]; abel⟩
  · intro q
    constructor
    · rintro ⟨i,j,h⟩
      exact ⟨i,j-1,by rw [sub_smul,one_smul,← add_sub_assoc,h,add_sub_cancel_right]⟩
    · rintro ⟨i,j,rfl⟩
      exact ⟨i,j+1,by rw [add_smul,one_smul]; abel⟩

theorem coset_periodic {p u v : Pt} (hd : det u v ≠ 0) : DoublyPeriodic (coset p u v) :=
  ⟨u,v,hd,coset_periods p u v⟩

theorem pull_lattice (u v : Pt) :
    Plane.pull (Plane.lattice (Plane.embed u) (Plane.embed v)) = coset 0 u v := by
  ext q
  rw [Plane.pull,Set.mem_preimage,Plane.mem_lattice,mem_coset]
  apply exists_congr
  intro i
  apply exists_congr
  intro j
  simp only [Plane.embed,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    zero_add]
  simp only [zsmul_eq_mul,Int.cast_id]
  norm_cast
  simp only [mul_comm]

def reflect (b : Bool) (v : Pt) : Pt := if b then v else (v.2,v.1)
def place (p : Pt) (b : Bool) (T : Set Pt) := {q | reflect b (q-p) ∈ T}

@[simp] theorem reflect_twice (b : Bool) (v : Pt) : reflect b (reflect b v) = v := by
  cases b <;> simp [reflect]
@[simp] theorem reflect_add (b : Bool) (u v : Pt) : reflect b (u+v) = reflect b u + reflect b v := by
  cases b <;> simp [reflect]
@[simp] theorem reflect_smul (b : Bool) (i : ℤ) (v : Pt) :
    reflect b (i • v) = i • reflect b v := by cases b <;> simp [reflect]

theorem reflect_inj (b : Bool) : Function.Injective (reflect b) :=
  Function.LeftInverse.injective (reflect_twice b)

theorem place_covers {T : Set Pt} {t r : ℕ} (h : Covers t r T) (p : Pt) (b : Bool) :
    Covers t r (place p b T) := by
  intro q
  obtain ⟨s,hs,hh⟩ := h (reflect b (q-p))
  refine ⟨s.image (fun z => p+reflect b z),?_,?_⟩
  · intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    simpa [place] using hs z hz
  · rw [sum_image (fun _ _ _ _ he => reflect_inj b (add_left_cancel he))]
    refine hh.trans_eq (sum_congr rfl fun z _ => ?_)
    cases b <;> simp [reflect,power,dist] <;> omega

theorem place_bound (T : Set Pt) (p : Pt) (b : Bool) (n : ℕ) :
    (sites (place p b T) n).card ≤ (sites T (n+dist p 0)).card ∧
    (sites T n).card ≤ (sites (place p b T) (n+dist p 0)).card := by
  constructor
  · apply card_le_card_of_injOn (fun z => reflect b (z-p))
    · intro x hx
      rw [SetLike.mem_coe,mem_sites,mem_box] at hx ⊢
      exact ⟨by cases b <;> simp [reflect,dist,abs_eq_max_neg] <;> omega,hx.2⟩
    · exact fun _ _ _ _ he => sub_left_inj.mp (reflect_inj b he)
  · apply card_le_card_of_injOn (fun z => p+reflect b z)
    · intro x hx
      rw [SetLike.mem_coe,mem_sites,mem_box] at hx ⊢
      exact ⟨by cases b <;> simp [reflect,dist,abs_eq_max_neg] <;> omega,by simpa [place] using hx.2⟩
    · exact fun _ _ _ _ he => reflect_inj b (add_left_cancel he)

theorem coset_placed (p u v : Pt) (b : Bool) :
    place p b (coset 0 u v) = coset p (reflect b u) (reflect b v) := by
  ext q
  change reflect b (q-p) ∈ coset 0 u v ↔ _
  rw [mem_coset,mem_coset]
  apply exists_congr
  intro i
  apply exists_congr
  intro j
  rw [zero_add,← (reflect_inj b).eq_iff (a := i • u + j • v),reflect_twice,
    reflect_add,reflect_smul,reflect_smul,eq_sub_iff_add_eq]
  abel

theorem coset_density {p u v : Pt} (hd : det u v ≠ 0) :
    density (coset p u v) = 1 / |(det u v:ℝ)| := by
  have hd' : Plane.det (Plane.embed u) (Plane.embed v) = (det u v:ℝ) := by
    simp [Plane.det,Plane.embed,det,mul_comm]
  have h₀ : Plane.det (Plane.embed u) (Plane.embed v) ≠ 0 := by rw [hd']; exact_mod_cast hd
  have hi : Plane.Integral (Plane.lattice (Plane.embed u) (Plane.embed v)) :=
    Plane.integral_lattice ⟨u,rfl⟩ ⟨v,rfl⟩
  have hz := Plane.lattice_pull_density h₀ hi
  rw [pull_lattice,hd'] at hz
  obtain ⟨n,hn,ht⟩ := (coset_periodic (p := 0) hd).square
  have h : coset p u v = {q | q-p ∈ coset 0 u v} := by
    rw [← show place p true (coset 0 u v) = coset p u v by simpa [reflect] using coset_placed p u v true]
    rfl
  have ht' : Repeats n (coset p u v) := by
    rw [h]
    exact fun q => repeats_add ht q (-p)
  rw [density_period hn ht']
  rw [density_period hn ht] at hz
  have he : (sites (coset p u v) n).card = (sites (coset 0 u v) n).card := by
    rw [h,← visits_zero,← visits_zero]
    simp only [visits,add_zero,Set.mem_ofPred_eq,sub_eq_add_neg]
    exact sum_shift hn (fun q => if q ∈ coset 0 u v then (1:ℕ) else 0)
      (by intro q; simp [ht q]) (-p)
  rw [he,hz]

end Broadcast.Grid
end
