import Broadcast.OriginalLattices
import Broadcast.Results
/-! The two-coset witness as a single set of integer towers embedded
in the plane. Standard patterns use a positive integer modulus, all
integer slopes and coprimality with nearest distance on the real line. -/
open scoped ENNReal
noncomputable section
namespace Broadcast.Text

theorem F {t : ℕ} (ht : 4≤t) :
    let k := t/2
    let e := t%2
    let d := if t=6 then 1 else (k+4-4*e)/8
    let z := 2/((5*(k:ℝ)-4*d)*(k+(d:ℝ)+e))
    ∃ p q v, rankTwo p q ∧ Disjoint (translate 0 p q) (translate v p q) ∧
      onGrid t t (pair p q v) ∧ upper (pair p q v) = z ∧
      inPlane t t (place '' pair p q v) ∧ upperPlane (place '' pair p q v) = ENNReal.ofReal z ∧
      (((5≤t ∧ t%2=1) ∨ (10≤t ∧ t%2=0)) → z < 2/((t:ℝ)^2+bonus t)) ∧
      (16 ∣ t → ¬gridLattice (pair p q v) ∧ ¬realLattice (place '' pair p q v) ∧
        IsLeast (realLatticeValues t t) (upperPlane (place '' pair p q v)) ∧
        upper (pair p q v)=128/(81*(t:ℝ)^2)) := by
  obtain ⟨p,q,v,hi,hb,hc,hd,_,hl,hp,he,hs,hm⟩ := Paper.F t ht
  have ha : place '' pair p q v=Grid.lifted p q v := Grid.embed_pair p q v
  have hpos : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  refine ⟨p,q,v,sub_ne_zero.mp hi,hb,(grid_iff ..).mpr hc,by rw [upper_eq];exact hd,?_⟩
  rw [ha,plane_iff hpos.le,upperPlane_eq,bonus_eq (by omega),Int.cast_natCast]
  refine ⟨⟨hl,hp⟩,he,hs,fun h => ?_⟩
  obtain ⟨hu,hv,he',hd'⟩ := hm h
  rw [grid_lattice_iff,real_lattice_iff,he',Plane.exact_E hpos le_rfl,upper_eq]
  exact ⟨hu,hv,E hpos le_rfl,hd'⟩

theorem closest_iff (A d m x : ℤ) (hd : 0<d) :
    closest ((A:ℝ)/d) m x ↔ Grid.Index.Nearest A d m x := by
  have hp : (0:ℝ)<d := by exact_mod_cast hd
  have h (y : ℤ) : |(A:ℝ)/d-y|=↑|A-d*y|/(d:ℝ) := by
    rw [div_sub' hp.ne',abs_div,abs_of_pos hp]
    push_cast
    rfl
  simp only [closest,Grid.Index.Nearest,Int.isCoprime_iff_gcd_eq_one,h,
      div_le_div_iff_of_pos_right hp,Int.cast_le]

theorem rounded_iff (A d i : ℤ) (hd : 0<d) :
    rounded ((A:ℝ)/d) i ↔ Grid.Index.Nearest A d 1 i := by
  rw [←closest_iff _ _ _ _ hd]
  simp [rounded,closest,Int.isCoprime_iff_gcd_eq_one]

theorem standard_eq (l : ℕ) (h : ℤ) : standard l h=Grid.cyclic l h {0} :=
  Set.ext fun _ => Grid.congruence.symm

theorem standard_values (t r : ℕ) (d : ℝ) :
    d ∈ standardValues t r ↔ ∃ T, Grid.Standard T ∧ Grid.Covers t r T ∧ Grid.density T=d := by
  constructor
  · rintro ⟨l,h,hl,hc,he⟩
    have heq : standard l h=Grid.cyclic l.toNat h {0} := by
      rw [←standard_eq,Int.toNat_of_nonneg hl.le]
    rw [grid_iff] at hc
    rw [upper_eq] at he
    exact ⟨_,⟨_,h,by omega,heq⟩,hc,he⟩
  · rintro ⟨_,⟨l,h,hl,rfl⟩,hc,he⟩
    refine ⟨l,h,by omega,?_⟩
    rwa [standard_eq,grid_iff,upper_eq,and_iff_right hc]

theorem standard_minimum {t r : ℕ} (ht : 3≤t) (hr : 2≤r) (hrt : r≤t) :
    IsLeast (standardValues t r) (Grid.deltaStandard t r) := by
  constructor
  · rw [standard_values,Grid.exact_I ht hr hrt]
    exact Grid.Index.attain_I ⟨ht,hr,hrt⟩
  · intro d hd
    obtain ⟨T,hT,hc,rfl⟩ := (standard_values ..).mp hd
    exact Grid.standard_le hT hc

def choices (t r : ℕ) (x j i : ℤ) :=
  let D := 2*(t:ℤ)-r
  let C := 4*(t:ℤ)-r
  let m := (r:ℤ)/2
  let M := C/2
  closest (((D-m:ℤ):ℝ)/2) m x ∧
    (2∣C → closest (((3*M:ℤ):ℝ)/16) M j ∧ rounded (((3*M+5:ℤ):ℝ)/16) i)

def predicted (t r : ℕ) (x j i : ℤ) : ℝ :=
  let D := 2*(t:ℤ)-r
  let C := 4*(t:ℤ)-r
  let m := (r:ℤ)/2
  let M := C/2
  let S₁ := if r=12 ∧ 6∣t then D^2+24 else D^2+m^2-(D-m-2*x)^2
  let S₂ := if 2∣C then 6*M*j-16*j^2 else H2 t r
  let S₃ := if 2∣C then (M+1-2*i)*(4*i-2)+(M+1-4*i)*(2*i) else 0
  if t=8 ∧ r=8 then 1/39 else 2/((max S₁ (max S₂ S₃):ℤ):ℝ)

theorem choices_iff (t r : ℕ) (x j i : ℤ) :
    choices t r x j i ↔
    Grid.Index.Nearest (Grid.Index.D t r-Grid.Index.half r) 2 (Grid.Index.half r) x ∧
    (Grid.Index.e t r=0 →
      Grid.Index.Nearest (3*Grid.Index.M t r) 16 (Grid.Index.M t r) j ∧
      Grid.Index.Nearest (3*Grid.Index.M t r+5) 16 1 i) := by
  have hx := closest_iff (Grid.Index.D t r-Grid.Index.half r) 2 (Grid.Index.half r) x (by decide)
  have hj := closest_iff (3*Grid.Index.M t r) 16 (Grid.Index.M t r) j (by decide)
  have hi := rounded_iff (3*Grid.Index.M t r+5) 16 i (by decide)
  rw [Int.cast_ofNat] at hx hj hi
  rw [←hx,←hj,←hi]
  simp only [choices,Int.dvd_iff_emod_eq_zero]
  rfl

theorem choices_exist (t r : ℕ) : ∃ x j i, choices t r x j i :=
  ⟨_,_,_,(choices_iff ..).mpr ⟨Grid.Index.near_x t r,fun _ =>
    ⟨Grid.Index.near_j t r,Grid.Index.near_i t r⟩⟩⟩

theorem I {t r : ℕ} (ht : 3≤t) (hr : 2≤r) (hrt : r≤t)
    (x j i : ℤ) (h : choices t r x j i) :
    IsLeast (standardValues t r) (predicted t r x j i) := by
  have hn := (choices_iff ..).mp h
  have hv := (Paper.I t r ht hr hrt).1 x j i hn.1 hn.2
  have he : Grid.deltaStandard t r=predicted t r x j i := by
    rw [hv]
    have hp : (2:ℤ)∣4*(t:ℤ)-r ↔ Grid.Index.e t r≠1 := by
      unfold Grid.Index.e Grid.Index.C;omega
    simp only [predicted,hp,ite_not,Nat.dvd_iff_mod_eq_zero]
    rfl
  exact he ▸ standard_minimum ht hr hrt

end Broadcast.Text
end
