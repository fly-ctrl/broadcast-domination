import Broadcast.PlaneClassA
import Broadcast.StandardSmall
import Broadcast.Signals
import Broadcast.Leading
import Broadcast.Count33
import Broadcast.SlopeExamples
/-! One entry point per result, arranged as in Section 1 of the
version 2.0.0 preprint. The underlying definitions and theorems are
also exported separately. All sets are sets of physical points. -/
open scoped ENNReal
noncomputable section
namespace Broadcast.Paper

theorem A :
    (∀ t r : ℕ, 2≤r → r≤t →
      Grid.delta t r ≤ 2/((2*(t:ℝ)-r)^2+Grid.F r) ∧
      (80*(r:ℤ)≤2*t-r →
        Grid.delta t r = 2/((2*(t:ℝ)-r)^2+Grid.F r) ∧
        (4≤r → ∀ T, (Grid.Minimizer t r T ↔ Grid.Tilted t r T) ∧
          (Grid.Minimizer t r T → Grid.Single T)))) ∧
    (∀ t r : ℝ, 0<r → r≤t →
      Plane.delta t r ≤ ENNReal.ofReal (2/((2*t-r)^2+r^2/4)) ∧
      (80*r≤2*t-r →
        Plane.delta t r = ENNReal.ofReal (2/((2*t-r)^2+r^2/4)) ∧
        ∀ T, (Plane.Local T ∧ Plane.DoublyPeriodic T ∧ Plane.Covers t r T ∧
          Plane.density T=Plane.delta t r ↔ Plane.Orbit T (Plane.Test.shape₁ t r)) ∧
          (Plane.Local T → Plane.DoublyPeriodic T → Plane.Covers t r T →
            Plane.density T=Plane.delta t r → Plane.Single T))) := by
  constructor
  · intro t r hr ht
    refine ⟨Grid.grid_A hr ht,fun h => ?_⟩
    have hd : 80*r≤2*t-r := by omega
    exact ⟨Grid.exact_A hr hd,fun hr' T => ⟨Grid.classify_A hr' hd T,
      fun ho => Grid.periodic_A hr' hd ho.1 ho.2.1 ho.2.2⟩⟩
  · exact fun _ _ hr ht => ⟨Plane.Gap.plane_A hr ht,fun hd =>
      ⟨Plane.exact_A hr hd,fun T => ⟨Plane.classify_A hr hd T,Plane.periodic_A hr hd⟩⟩⟩

open Grid

theorem B :
    (∀ T, ¬Covers 1 3 T ∧ ¬Covers 1 4 T) ∧
    delta 2 3=1/2 ∧ delta 3 3=3/17 ∧
    (∀ t : ℕ, 4≤t → delta t 3=1/(2*(t:ℝ)^2-6*t+5)) ∧
    delta 2 4=2/3 ∧ delta 3 4=2/9 ∧
    (∀ t : ℕ, 4≤t → delta t 4=1/(2*((t:ℝ)-2)^2+2)) ∧
    (∀ t, 2≤t → ∀ T, (Minimizer t 3 T ↔ Class3 t T) ∧ (Minimizer t 4 T ↔ Class4 t T)) ∧
    (∀ h : ℤ → Bool, Covers 4 4 (chain h) ∧ density (chain h)=1/10 ∧
      (DoublyPeriodic (chain h) ↔ Recurs h) ∧
      (∀ c, ∃ a, Phases h a ∧ a 0=c) ∧
      ∀ a, Phases h a → Covers 3 4 (pairs h a) ∧ density (pairs h a)=2/9 ∧
        (DoublyPeriodic (pairs h a) ↔ Recurs h)) ∧
    (∀ T, Covers 3 3 T → ∀ s, density (exceptions T model17 s) ≤
      (diamond 0 (s+28)).card * 29952 * (17*density T/3-1)) := exact_B

theorem D (t : ℕ) (ht : 3≤t) (T : Set Pt) :
    (∃ k : ℕ, ∀ p, (∑' q, T.indicator (power t p) q)=k) ↔
    AxisPeriods (2*t) T ∧
      ∃ k, ∀ u ∈ ({(1,0),(0,1),(1,-1),(1,1)} : Finset Pt), ∀ p : Pt,
        ∑ i ∈ Finset.range (2*t), bit T (p+i • u) = k := by
  simp only [(all_towers _ _ _).2]
  exact exact_D_common ht T

theorem E (t r : ℝ) (hr : 0<r) (ht : r≤t) :
    Plane.deltaLat t r = ENNReal.ofReal (2/max ((2*t-r)^2+r^2/4) (9*(4*t-r)^2/64)) ∧
    (∀ T, Plane.Single T ∧ Plane.Covers t r T ∧ Plane.density T=Plane.deltaLat t r ↔
      (r/t≤(92-16*Real.sqrt 2)/71 ∧ Plane.Orbit T (Plane.Test.shape₁ t r)) ∨
      ((92-16*Real.sqrt 2)/71≤r/t ∧ Plane.Orbit T (Plane.Test.shape₂ t r))) ∧
    (∀ T, ¬(Plane.Orbit T (Plane.Test.shape₁ t r) ∧ Plane.Orbit T (Plane.Test.shape₂ t r))) ∧
    Plane.deltaLat 1 1=ENNReal.ofReal (128/81) :=
  ⟨Plane.exact_E hr ht,Plane.classify_E hr ht,Plane.distinct_E hr ht,Plane.lattice_diagonal⟩

open Grid.Diagonal in
theorem F (t : ℕ) (ht : 4≤t) :
    let k := t/2
    let e := t%2
    let d := if t=6 then 1 else (k+4-4*e)/8
    let z := 2/((5*(k:ℝ)-4*d)*(k+(d:ℝ)+e))
    ∃ p q v, det p q ≠ 0 ∧ Disjoint (coset 0 p q) (coset v p q) ∧
      Covers t t (pair p q v) ∧ density (pair p q v) = z ∧ delta t t ≤ z ∧
      Plane.Local (lifted p q v) ∧ Plane.Covers t t (lifted p q v) ∧
      Plane.density (lifted p q v) = ENNReal.ofReal z ∧
      (((5≤t ∧ t%2=1) ∨ (10≤t ∧ t%2=0)) → z < 2/((t:ℝ)^2+Grid.F t)) ∧
      (16 ∣ t → ¬Single (pair p q v) ∧ ¬Plane.Single (lifted p q v) ∧
        Plane.density (lifted p q v) = Plane.deltaLat t t ∧
        density (pair p q v) = 128/(81*(t:ℝ)^2)) := by
  have h := split_pair ht
  obtain ⟨hg,hp,hd,hu,hi,hm⟩ := exact_F ht
  exact ⟨P t,Q t,W t,h.independent,h.disjoint,hg,hd,hu,Plane.Apart.finite h,hp,
    plane_density ht,fun hh => hd.symm.trans_lt (hi hh),hm⟩

open Grid.Index

theorem G (t r : ℕ) (ht : 3≤t) (hr : 2≤r) (hrt : r≤t) :
    deltaLat t r=2/(max (H₁ t r) (H₂ t r):ℤ) ∧
    (∃ T, Single T ∧ Covers t r T ∧ density T=deltaLat t r) ∧
    ∀ T, (Single T ∧ Covers t r T ∧ density T=deltaLat t r ↔ Index.Orbit t r T) := by
  obtain ⟨T,hs,hc,he⟩ := attain (t:=t) (r:=r) ⟨ht,hr,hrt⟩
  exact ⟨exact_G ht hr hrt,⟨T,hs,hc,he.trans (exact_G ht hr hrt).symm⟩,classify_G ht hr hrt⟩

theorem H :
    (∀ t r : ℕ, 3≤t → 2≤r → r≤t → max (H₁ t r) (H₂ t r)<H₃ t r →
      (t,r)≠(6,6) → Beats t r) ∧
    (∀ f : ℕ, ((Finset.range 32).filter fun a : ℕ => Class (3*(a:ℤ)+f)).card=23 ∧
      ∀ t : ℕ, 100*(f+1)≤t → Class (Index.C t (t-f)) → Beats t (t-f)) ∧
    (∀ t : ℕ, 7≤t → Class (Index.C t t) → Beats t t) ∧
    (∀ c : ℤ, Class c ↔ c%2=1 ∨ 3*c%32 ∈ ({10,12,14,16,18,20,22} : Finset ℤ)) :=
  ⟨fun _ _ => exact_H,fun f => ⟨(classes_H f).1,
      fun t ht h => (classes_H f).2 t ht ((residue_of_difference (by omega)).mp h)⟩,
    fun _ => diagonal_H,class_eq⟩

theorem I (t r : ℕ) (ht : 3≤t) (hr : 2≤r) (hrt : r≤t) :
    (∀ x j i : ℤ, Nearest (Index.D t r-half r) 2 (half r) x →
      (e t r=0 → Nearest (3*M t r) 16 (M t r) j ∧ Nearest (3*M t r+5) 16 1 i) →
      deltaStandard t r = if t=8 ∧ r=8 then 1/39 else
        2/((max (firstScore t r x) (max (secondScore t r j) (thirdScore t r i)) : ℤ):ℝ)) ∧
    (let (l,a) := optimalPattern t r
     0<l ∧ a<l ∧ Covers t r (cyclic l a {0}) ∧
     density (cyclic l a {0}) = deltaStandard t r ∧
     ∀ (m : ℕ) (b : ℤ), 0<m → Covers t r (cyclic m b {0}) → m ≤ l) := by
  refine ⟨?_,optimalPattern_correct ⟨ht,hr,hrt⟩⟩
  intro x j i hx hq
  rcases even_or_odd t r with he|he
  · exact ties_I ht hr hrt x j i hx (hq he).1 (hq he).2
  simpa only [secondScore,thirdScore,he,↓reduceIte] using
    ties_I ht hr hrt x _ _ hx (near_j t r) (near_i t r)

end Broadcast.Paper
end
