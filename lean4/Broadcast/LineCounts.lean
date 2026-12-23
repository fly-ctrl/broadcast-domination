import Broadcast.TorusLines
import Broadcast.RawCriterion
/-! §19. Prescribe the *number* of towers on each modular line.
This checks existence for every admissible line count, including both
endpoints. The affine-parameter and level-set formulations agree. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid
variable {n t k r : ℕ} {T : Set Pt}

def HasCounts (n k : ℕ) (T : Set Pt) :=
  AxisPeriods n T ∧ ∀ d∈({(1,0),(0,1),(1,-1),(1,1)} : Finset Pt), ∀ p : Pt,
    ∑ i∈range n, bit T (p+i • d)=k

theorem HasCounts.le (h : HasCounts n k T) : k≤n := by
  rw [←h.2 (1,0) (by decide) 0]
  exact (sum_le_card_nsmul _ _ 1 (fun i _ => by unfold bit;split <;> decide)).trans_eq (by simp)

theorem HasCounts.row (h : HasCounts (2*t) k T) (x : ℤ) :
    ∑ y∈Ico (-(t:ℤ)) t, bit T (x,y)=k := by
  rw [←h.2 (0,1) (by decide) (x,-(t:ℤ))]
  symm
  apply sum_bij (fun (i : ℕ) _ => -(t:ℤ)+i)
  · intro i hi;rw [mem_range] at hi; rw [mem_Ico];omega
  · intro i hi j hj he;omega
  · intro y hy;rw [mem_Ico] at hy
    exact ⟨(y+t).toNat,mem_range.mpr (by omega),by omega⟩
  · intro i _;simp

theorem HasCounts.sites (h : HasCounts (2*t) k T) :
    (Grid.sites T t).card=2*t*k := by
  have he := tower_const t 1 T
  rw [Nat.mul_one] at he
  rw [←he]
  change (∑ p∈box t, bit T p)=_
  rw [box,sum_product]
  simp only [h.row,sum_const,Int.card_Ico,smul_eq_mul]
  congr 1; omega

theorem HasCounts.relation (ht : 0<t) (h : HasCounts (2*t) k T)
    (he : ∀ p, rawSignal t T p=r) : 6*r=(2*t^2+1)*k := by
  have ha := raw_total ht h.1 he
  rw [box_card,h.sites] at ha
  apply Nat.eq_of_mul_eq_mul_left (show 0<2*t^2 by positivity)
  calc
    _ = 3*(4*t^2*r) := by ring
    _ = 3*(2*t*k*mass t t) := by rw [ha]
    _ = 2*t*k*(3*mass t t) := by ring
    _ = _ := by rw [raw_integer];ring

theorem HasCounts.multiple (ht : 3≤t) (h : HasCounts (2*t) k T) :
    Nat.gcd 6 (2*t) ∣ k := by
  obtain ⟨r,hr⟩ := (exact_D_common ht T).mpr ⟨h.1,k,h.2⟩
  have hc : Nat.Coprime (Nat.gcd 6 (2*t)) (2*t^2+1) := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    rw [Nat.gcd_eq_one_iff]
    intro d hd he
    have hd' := dvd_mul_of_dvd_left (dvd_trans hd (Nat.gcd_dvd_right ..)) t
    rw [show 2*t*t=2*t^2 by ring] at hd'
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd').mp he)
  apply hc.dvd_of_dvd_mul_left
  rw [←h.relation (by omega) hr]
  exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _

theorem strip_counts (hn : 0<n) (hk : k≤n) (hd : Nat.gcd 6 n ∣ k) :
    HasCounts n k (Strip.strip n 2 k) := by
  refine ⟨strip_axes ..,?_⟩
  intro d h p
  apply Strip.line hn hk
  have hs : (d.1-2*d.2).natAbs ∣ 6 := by
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide
  have hh : Int.gcd (d.1-2*d.2) (n:ℤ) ∣ k := by
    rw [Int.gcd_eq_natAbs,Int.natAbs_natCast]
    exact dvd_trans (Nat.gcd_dvd_gcd_of_dvd_left _ hs) hd
  obtain ⟨i,j,he⟩ := Int.gcd_dvd_iff.mp hh
  exact ⟨i,j,by rw [mul_comm i];exact he⟩

theorem prescribed_counts (ht : 3≤t) (k : ℕ) :
    (∃ T, HasCounts (2*t) k T) ↔ k≤2*t ∧ Nat.gcd 6 (2*t) ∣ k := by
  constructor
  · rintro ⟨T,h⟩
    exact ⟨h.le,h.multiple ht⟩
  · exact fun ⟨hk,hd⟩ => ⟨_,strip_counts (by omega) hk hd⟩

end Broadcast.Grid
end
