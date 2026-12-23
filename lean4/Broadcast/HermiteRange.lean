import Broadcast.HermiteSpacing
/-! The finite index bound and the scope of a complete §32 scan.
Neither a claimed optimum nor a lower bound from the classification
is required as input. -/
open Finset
namespace Broadcast.Grid.Hermite
variable {h : Code} {t r n : ℕ} {u v : Pt}

def band (n : ℕ) : List Code :=
  (List.range n).flatMap fun i =>
    let a := i+1
    (List.range (n/a)).flatMap fun j : ℕ =>
      (List.range a).map fun b : ℕ => ⟨a,b,(j:ℤ)+1⟩

def index (h : Code) := h.a*h.g

theorem band_spec : h∈band n ↔ Good h ∧ index h ≤ n := by
  simp only [band,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨i,hi,j,hj,b,hb,rfl⟩
    have hx := (Nat.le_div_iff_mul_le (show 0 < i+1 by omega)).mp (show j+1 ≤ n/(i+1) from hj)
    rw [mul_comm] at hx
    refine ⟨⟨by simp,by dsimp;omega,by simp,by dsimp;omega⟩,?_⟩
    dsimp only [index]
    exact_mod_cast hx
  · rintro ⟨⟨ha,hg,hb,hb'⟩,hc⟩
    unfold index at hc
    have hu : h.a≤n := le_trans (Int.le_of_dvd (mul_pos ha hg) (dvd_mul_right ..)) hc
    refine ⟨(h.a-1).toNat,by omega,(h.g-1).toNat,?_,h.b.toNat,by omega,?_⟩
    · apply (Nat.le_div_iff_mul_le (show 0 < (h.a-1).toNat+1 by omega)).mpr
      rw [mul_comm]
      apply Int.ofNat_le.mp
      rw [Int.natCast_mul,show (((h.a-1).toNat+1:ℕ):ℤ)=h.a by omega,
        show (((h.g-1).toNat+1:ℕ):ℤ)=h.g by omega]
      exact hc
    cases h
    rw [Code.mk.injEq]
    dsimp at *
    omega

theorem cap (hh : Good h) (hr : 0<r) (ht : r≤t) (hc : Covers t r (basis h)) :
    index h ≤ ((mass t r/r:ℕ):ℤ) := by
  have hm : 0<mass t r := by
    apply sum_pos (fun i _ => Nat.succ_pos _)
    exact nonempty_range_iff.mpr hr.ne'
  have hu := counting hc ht (.inl le_rfl)
  have hi := (determinant hh).2
  have hp : (0:ℝ)<h.a*h.g := by exact_mod_cast hi
  rw [fraction hh,div_le_div_iff₀ (by positivity) hp,one_mul] at hu
  have hz : (r:ℤ)*(h.a*h.g)≤mass t r := by exact_mod_cast hu
  have he : (index h).toNat*r≤mass t r := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_mul,index, Int.toNat_of_nonneg hi.le,mul_comm]
    exact hz
  have := (Nat.le_div_iff_mul_le hr).mpr he
  omega

def catalogue (t r : ℕ) : Finset Code :=
  ((band (mass t r/r)).filter fun h => check h t r).toFinset

theorem catalogue_iff (hr : 0<r) (ht : r≤t) :
    h∈catalogue t r ↔ Good h ∧ Covers t r (basis h) := by
  rw [catalogue,List.mem_toFinset,List.mem_filter,band_spec]
  exact ⟨fun h => ⟨h.1.1,(check_iff h.1.1).mp h.2⟩,
    fun ⟨hh,hc⟩ => ⟨⟨hh,cap hh hr ht hc⟩,(check_iff hh).mpr hc⟩⟩

theorem one_entry (hr : 0<r) (ht : r≤t) (hd : det u v≠0) (hc : Covers t r (coset 0 u v)) :
    ∃! h, h∈catalogue t r ∧ coset 0 u v=basis h := by
  obtain ⟨h,⟨hh,he⟩,hu⟩ := canonical hd
  exact ⟨h,⟨(catalogue_iff hr ht).mpr ⟨hh,he ▸ hc⟩,he⟩,
    fun k hk => hu k ⟨((catalogue_iff hr ht).mp hk.1).1,hk.2⟩⟩

end Broadcast.Grid.Hermite
