import Broadcast.InverseStrength
/-! Section 16. For the congruence x−e y=0 modulo d there are d
receiver classes. A shell increments one class for every offset,
labelled by its own residue. -/
open Finset
namespace Broadcast.Grid.Inverse
open Raw
variable {d t i r : ℕ} {e : ℤ} {p q : Pt}

def phase (d : ℕ) (e : ℤ) (q : Pt) := (res d e q).toNat
def hit (d : ℕ) (e : ℤ) (i : ℕ) (q : Pt) := if phase d e q=i then 1 else 0
def receiver (i : ℕ) : Pt := (i,0)
abbrev pattern (d : ℕ) (e : ℤ) := cyclic d e {0}
noncomputable def ball (t : ℕ) := (diamond 0 t).filter (fun q => dist q 0 < t)
noncomputable def tally (d : ℕ) (e : ℤ) (i t : ℕ) := ∑ q∈ball t, hit d e i q
noncomputable def light (d : ℕ) (e : ℤ) (i t : ℕ) := rawSignal t (pattern d e) (receiver i)

theorem phase_lt (hd : 0<d) (e : ℤ) (q : Pt) : phase d e q<d := by
  have := Int.emod_lt_of_pos (q.1-e*q.2) (show (0:ℤ)<d by omega)
  unfold phase res;omega

theorem phase_rec (hi : i<d) (e : ℤ) : phase d e (receiver i)=i := by
  simp [phase,res,receiver,Int.emod_eq_of_lt (show (0:ℤ) ≤ i by omega) (show (i:ℤ)<d by omega)]

theorem same_class (hd : 0<d) (e : ℤ) (p q : Pt) :
    p+ -q∈pattern d e ↔ phase d e q=phase d e p := by
  have h := Int.emod_nonneg (q.1-e*q.2) (show (d:ℤ)≠0 by omega)
  have h' := Int.emod_nonneg (p.1-e*p.2) (show (d:ℤ)≠0 by omega)
  have he : (p.1+ -q.1-e*(p.2+ -q.2)) = p.1-e*p.2-(q.1-e*q.2) := by ring
  simp only [pattern,phase,cyclic,res,Set.mem_ofPred_eq,mem_singleton,Prod.fst_add,Prod.snd_add,
    Prod.fst_neg,Prod.snd_neg,he]
  rw [←Int.emod_eq_emod_iff_emod_sub_eq_zero]
  omega

theorem signal_by_phase (hd : 0<d) (e : ℤ) (p : Pt) (t : ℕ) :
    rawSignal t (pattern d e) p=∑ q∈diamond 0 t, kernel t q * hit d e (phase d e p) q := by
  rw [Stride.raw_sum,← Grid.neg_sum]
  apply sum_congr rfl
  intro q _
  have he : kernel t (-q)=kernel t q := by simp [kernel,power,dist]
  simp only [Stride.term,he,bit,hit,same_class hd]

theorem light_eq (hi : i<d) (e : ℤ) (t : ℕ) :
    light d e i t=∑ q∈diamond 0 t, kernel t q * hit d e i q := by
  rw [light,signal_by_phase (by omega),phase_rec hi]

theorem phase_test (hd : 0<d) :
    Covers t r (pattern d e) ↔ ∀ i : ℕ, i<d → r ≤ light d e i t := by
  rw [raw_iff]
  refine ⟨fun h i _ => h _,fun h p => ?_⟩
  rw [signal_by_phase hd,←light_eq (phase_lt hd e p)]
  exact h _ (phase_lt hd e p)

@[simp] theorem ball_iff : q∈ball t ↔ dist q 0<t := by simp [ball];omega
theorem ball_next (t : ℕ) : ball (t+1)=diamond 0 t := by ext;simp

theorem start (hi : i<d) (e : ℤ) : light d e i 0=0 ∧ tally d e i 0=0 := by
  simp [light_eq hi,kernel,power,tally,show ball 0=∅ by ext;simp]

theorem accumulate (hi : i<d) (e : ℤ) (t : ℕ) :
    light d e i (t+1)=light d e i t+tally d e i (t+1) := by
  rw [light_eq hi,light_eq hi,tally,ball_next,←sum_add_distrib]
  have hs : diamond 0 t ⊆ diamond 0 (t+1) := fun q hq =>
    mem_diamond.mpr (Nat.le_succ_of_le (mem_diamond.mp hq))
  rw [←sum_subset hs (f:=fun q => kernel (t+1) q*hit d e i q) (by
    intro q _ hq
    have hh : t < dist q 0 := lt_of_not_ge (mt mem_diamond.mpr hq)
    rw [kernel,power,Shell.symm,Nat.sub_eq_zero_of_le hh,zero_mul])]
  apply sum_congr rfl
  intro q hq
  have he : kernel (t+1) q=kernel t q+1 := by
    have hh := mem_diamond.mp hq
    rw [kernel,kernel,power,power,Shell.symm];omega
  rw [he,add_mul,one_mul]

theorem standard_high (hd : 0<d) (e : ℤ) (r : ℕ) : Covers (r+d) r (pattern d e) := by
  intro p
  let z := res d e p
  have hz : 0≤z := Int.emod_nonneg _ (by omega)
  have hu : z<d := Int.emod_lt_of_pos _ (by omega)
  refine ⟨{p+ -(z,(0:ℤ))},?_,?_⟩
  · simp only [mem_singleton,forall_eq,same_class hd]
    simp [phase,res,z]
  · rw [sum_singleton,power,dist];simp;omega

end Broadcast.Grid.Inverse
