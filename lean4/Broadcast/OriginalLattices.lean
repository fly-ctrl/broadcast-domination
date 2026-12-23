import Broadcast.OriginalValues
import Broadcast.ExactE
import Broadcast.ExactH
/-! Attainment in both single-lattice classes, expressed directly
by integer linear combinations of two independent vectors. -/
open scoped ENNReal
noncomputable section
namespace Broadcast.Text

theorem grid_lattice_iff (T : Set Z) : gridLattice T ↔ Grid.Single T := by
  simp only [gridLattice,Grid.Single,rankTwo,Grid.det,sub_ne_zero,translate,Grid.coset]

theorem real_translate (p u v : R) :
    {q | ∃ i j : ℤ, p + i • u + j • v = q} = Plane.shift p (Plane.lattice u v) := by
  have h (i j : ℤ) : i • u + j • v = (u.1*i+v.1*j, u.2*i+v.2*j) := by
    ext <;> simp [zsmul_eq_mul,mul_comm]
  ext q
  constructor
  · rintro ⟨i,j,rfl⟩
    exact ⟨_,Plane.mem_lattice.mpr ⟨i,j,rfl⟩,by rw [add_assoc p,h]⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨i,j,rfl⟩ := Plane.mem_lattice.mp hq
    exact ⟨i,j,by rw [add_assoc,h]⟩

theorem real_lattice_iff (T : Set R) : realLattice T ↔ Plane.Single T := by
  simp only [realLattice,Plane.Single,real_translate,Plane.det,sub_ne_zero,mul_comm (a:=(_ : R).2)]

theorem grid_lattice_values (t r : ℕ) (d : ℝ) :
    d ∈ latticeValues t r ↔
      ∃ T, Grid.Single T ∧ Grid.Covers t r T ∧ Grid.density T=d := by
  simp only [latticeValues,Set.mem_ofPred_eq,grid_lattice_iff,grid_iff,upper_eq]

theorem real_lattice_values {t : ℝ} (ht : 0≤t) (r : ℝ) (d : ℝ≥0∞) :
    d ∈ realLatticeValues t r ↔
      ∃ T, Plane.Single T ∧ Plane.Covers t r T ∧ Plane.density T=d := by
  simp only [realLatticeValues,Set.mem_ofPred_eq,real_lattice_iff,plane_iff ht,upperPlane_eq]
  exact exists_congr fun T => and_congr_right fun hs =>
    ⟨fun ⟨⟨_,hc⟩,he⟩ => ⟨hc,he⟩,fun ⟨hc,he⟩ => ⟨⟨hs.local_finite,hc⟩,he⟩⟩

theorem E {t r : ℝ} (hr : 0<r) (ht : r≤t) :
    IsLeast (realLatticeValues t r)
      (ENNReal.ofReal (2/max ((2*t-r)^2+r^2/4) (9*(4*t-r)^2/64))) := by
  rw [←Plane.exact_E hr ht]
  constructor
  · rw [real_lattice_values (hr.le.trans ht)]
    rcases le_total (r/t) ((92-16*Real.sqrt 2)/71) with h|h
    · exact ⟨_,(Plane.classify_E hr ht _).mpr (.inl ⟨h,Plane.Orbit.refl _⟩)⟩
    · exact ⟨_,(Plane.classify_E hr ht _).mpr (.inr ⟨h,Plane.Orbit.refl _⟩)⟩
  · exact fun _ h => sInf_le ((real_lattice_values (hr.le.trans ht) _ _).mp h :
      _ ∈ {d | ∃ T,Plane.Single T ∧ Plane.Covers t r T ∧ Plane.density T=d})

/-- The first formula uses signed integer arithmetic, including r=2. -/
def H1 (t r : ℕ) : ℤ := (2*(t:ℤ)-r)^2+bonus r
def H2 (t r : ℕ) : ℤ :=
  let C := 4*(t:ℤ)-r
  let M := C/2
  let e := C%2
  let N := M+2*e
  let d := (3*N+8)/16
  6*N*d-16*d^2-2*e*(M+1)
def H3 (t r : ℕ) : ℤ :=
  let C := 4*(t:ℤ)-r
  let M := C/2
  let e := C%2
  let J := (3*M+e+4)/8
  J*(3*M+e-4*J)

theorem G {t r : ℕ} (ht : 3≤t) (hr : 2≤r) (hrt : r≤t) :
    IsLeast (latticeValues t r) (2/((max (H1 t r) (H2 t r) : ℤ):ℝ)) := by
  have h : H1 t r=Grid.Index.H₁ t r := by rw [H1,bonus_eq hr];rfl
  rw [h,show H2 t r=Grid.Index.H₂ t r from rfl,←Grid.exact_G ht hr hrt]
  constructor
  · rw [grid_lattice_values,Grid.exact_G ht hr hrt]
    exact Grid.Index.attain ⟨ht,hr,hrt⟩
  · intro d hd
    obtain ⟨T,hs,hc,rfl⟩ := (grid_lattice_values ..).mp hd
    exact Grid.Index.grid_lat_le hs hc

def pair (p q v : Z) := translate 0 p q ∪ translate v p q

theorem H {t r : ℕ} (ht : 3≤t) (hr : 2≤r) (hrt : r≤t)
    (hh : max (H1 t r) (H2 t r) < H3 t r) (hn : (t,r) ≠ (6,6)) :
    ∃ p q v, rankTwo p q ∧ Disjoint (translate 0 p q) (translate v p q) ∧
    onGrid t r (pair p q v) ∧ upper (pair p q v) = 2/(H3 t r:ℝ) ∧
    ∀ d ∈ latticeValues t r, upper (pair p q v) < d := by
  rw [H1,bonus_eq hr] at hh
  obtain ⟨p,q,v,hdet,hd,hc,hu,_,_,hb⟩ := Grid.exact_H ht hr hrt hh hn
  refine ⟨p,q,v,sub_ne_zero.mp hdet,hd,(grid_iff ..).mpr hc,by rw [upper_eq];exact hu,?_⟩
  intro d h
  obtain ⟨T,hs,ht,rfl⟩ := (grid_lattice_values ..).mp h
  rw [upper_eq]
  exact hb _ hs ht

end Broadcast.Text
end
