import Broadcast.Hermite
import Broadcast.ShellTable
/-! §32. Compare quotient coordinates in the original grid. Sum
kernel offsets *before* identifying quotient classes, so repeated
representatives cannot erase supplier multiplicities. -/
open Finset
namespace Broadcast.Grid.Hermite
open Raw
variable {h : Code} {t r : ℕ}

def rep (h : Code) (x : Pt) : Pt := ((x.1-h.b*(x.2/h.g))%h.a,x.2%h.g)
noncomputable def cell (h : Code) := Ico 0 h.a ×ˢ Ico 0 h.g

theorem cell_size (hh : Good h) : ((cell h).card:ℤ)=h.a*h.g := by
  rw [cell,card_product,Int.card_Ico,Int.card_Ico,Int.natCast_mul]
  simp [Int.toNat_of_nonneg hh.1.le,Int.toNat_of_nonneg hh.2.1.le]

theorem inside (hh : Good h) (p : Pt) : rep h p ∈ cell h := by
  exact mem_product.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ hh.1.ne',Int.emod_lt_of_pos _ hh.1⟩,
    mem_Ico.mpr ⟨Int.emod_nonneg _ hh.2.1.ne',Int.emod_lt_of_pos _ hh.2.1⟩⟩

theorem fixed {p : Pt} (hp : p ∈ cell h) : rep h p=p := by
  simp only [cell,mem_product,mem_Ico] at hp
  simp [rep,Int.ediv_eq_zero_of_lt hp.2.1 hp.2.2,Int.emod_eq_of_lt hp.1.1 hp.1.2,
    Int.emod_eq_of_lt hp.2.1 hp.2.2]

theorem same (hh : Good h) (p q : Pt) :
    p+ -q ∈ basis h ↔ rep h p=rep h q := by
  rw [mem_iff]
  simp only [rep,Prod.mk.injEq,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg]
  constructor
  · rintro ⟨m,n,hx,hy⟩
    have ey : p.2=q.2+n*h.g := by omega
    rw [ey,Int.add_mul_ediv_right _ _ hh.2.1.ne',Int.add_mul_emod_self_right]
    rw [show p.1-h.b*(q.2/h.g+n)=q.1-h.b*(q.2/h.g)+m*h.a by linear_combination hx]
    exact ⟨Int.add_mul_emod_self_right ..,rfl⟩
  · rintro ⟨hx,hy⟩
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,←Int.dvd_iff_emod_eq_zero] at hx
    obtain ⟨m,hm⟩ := hx
    refine ⟨m,p.2/h.g-q.2/h.g,?_,?_⟩
    · linear_combination hm
    linear_combination Int.emod_add_mul_ediv q.2 h.g -
      Int.emod_add_mul_ediv p.2 h.g + hy

theorem representative (hh : Good h) (p : Pt) :
    ∃! q, q∈cell h ∧ p+ -q∈basis h := by
  have hr := inside hh p
  exact ⟨rep h p,⟨hr,(same hh ..).mpr (fixed hr).symm⟩,fun q hq =>
    ((same hh ..).mp hq.2).trans (fixed hq.1) |>.symm⟩

def deposit (h : Code) (t : ℕ) (p q : Pt) : ℕ :=
  if rep h q=p then power t 0 q else 0

theorem sum_offsets (hh : Good h) (p : Pt) :
    rawSignal t (basis h) p=∑ q∈diamond 0 t, deposit h t (rep h p) q := by
  rw [Stride.raw_sum,← Grid.neg_sum]
  apply sum_congr rfl
  intro q _
  have he : kernel t (-q)=kernel t q := by simp [kernel,power,dist]
  simp only [Stride.term,he,bit,same hh,deposit,eq_comm (a:=rep h q) (b:=rep h p)]
  split <;> simp [kernel]

theorem cell_test (hh : Good h) :
    Covers t r (basis h) ↔ ∀ p∈cell h, r≤∑ q∈diamond 0 t, deposit h t p q := by
  rw [raw_iff]
  constructor
  · intro hc p hp
    have hp' := hc p
    rwa [sum_offsets hh,fixed hp] at hp'
  intro hc p
  rw [sum_offsets hh]
  exact hc _ (inside hh _)

end Broadcast.Grid.Hermite
