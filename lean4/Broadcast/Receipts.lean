import Broadcast.GridReduction
import Broadcast.Transport
import Broadcast.ExactD
import Broadcast.Short
/-! Section 19. Treat raw and capped counting by one local kernel.
Use either relative offsets (for compactness and translations) or
the actual contributing towers (for separation arguments). -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid
open Raw
variable {T : Set Pt} {t k r n : ℕ} {p q : Pt}

def receipt (t k : ℕ) (T : Set Pt) (p : Pt) :=
  ∑ v∈radius t, min k (kernel t v)*bit T (p+v)

def nearby (t : ℕ) (T : Set Pt) (p : Pt) :=
  (diamond p (t-1)).filter fun q => q∈T

@[simp] theorem in_nearby : q∈nearby t T p ↔ dist q p ≤ t-1 ∧ q∈T := by
  simp [nearby]

theorem receipt_raw (t : ℕ) (T : Set Pt) (p : Pt) : receipt t t T p=rawSignal t T p := by
  unfold receipt rawSignal
  exact sum_congr rfl fun v _ => by simp [kernel,power]

theorem receipt_sum (t k : ℕ) (T : Set Pt) (p : Pt) :
    receipt t k T p=∑ q∈nearby t T p, capped t k p q := by
  rw [nearby,sum_filter,offset_sum,receipt]
  apply sum_congr rfl
  intro d _
  have he : dist p (p+d)= dist 0 d := by simp [dist]
  simp [kernel,bit,capped,power,he]

theorem any_part {s : Finset Pt} (hs : ∀ q∈s, q∈T) (t k : ℕ) (p : Pt) :
    ∑ q∈s, capped t k p q ≤ receipt t k T p := by
  rw [receipt_sum]
  let u := s.filter (fun q => dist q p ≤ t-1)
  have he : ∑ q∈s, capped t k p q = ∑ q∈u, capped t k p q := by
    rw [show u=s.filter (fun q => dist q p ≤ t-1) by rfl,sum_filter]
    apply sum_congr rfl
    intro q _
    split
    · rfl
    · have hd : dist p q=dist q p := by simp [dist];omega
      unfold capped power
      omega
  rw [he]
  apply sum_le_sum_of_subset
  intro q hq
  exact in_nearby.mpr ⟨(mem_filter.mp hq).2,hs _ (mem_filter.mp hq).1⟩

theorem receipt_iff (hk : r ≤ k ∨ t ≤ k) :
    Covers t r T ↔ ∀ p, r ≤ receipt t k T p := by
  constructor
  · intro hv p
    obtain ⟨s,hs,hr⟩ := hv p
    exact (total_capped hr hk).trans (any_part hs _ _ _)
  · intro he p
    refine ⟨nearby t T p,fun _ hq => (in_nearby.mp hq).2,?_⟩
    have hp := he p
    rw [receipt_sum] at hp
    exact hp.trans (sum_le_sum fun _ _ => min_le_right _ _)

theorem raw_iff : Covers t r T ↔ ∀ p, r ≤ rawSignal t T p := by
  simp only [receipt_iff (Or.inr le_rfl : r≤t ∨ t≤t),receipt_raw]

theorem served (h : k ≤ t) (q : Pt) :
    ∑ p∈diamond q (t-1), capped t k p q = mass t k := by
  simp_rw [layer h]
  rw [sum_comm,mass]
  apply sum_congr rfl
  intro j hj
  rw [←card_filter,←diamond_card q]
  congr 1
  ext p
  simp only [mem_filter,mem_diamond]
  omega

theorem tower_receipt (h : k≤t) (p : Pt) : receipt t k Set.univ p=mass t k := by
  rw [receipt_sum]
  have he : nearby t Set.univ p=diamond p (t-1) := by simp [nearby]
  rw [he,←served h p]
  exact sum_congr rfl fun q _ => by unfold capped power dist;omega

theorem covers_univ_mass (hr : r≤mass t t) : Covers t r Set.univ :=
  (receipt_iff (Or.inr le_rfl)).mpr fun p => hr.trans_eq (tower_receipt le_rfl p).symm

theorem receipt_period (h : Repeats n T) (t k : ℕ) (p : Pt) :
    receipt t k T (wrap n p) = receipt t k T p :=
  sum_congr rfl fun v _ => by rw [bit_eq.mpr (repeats_add h p v)]

theorem receipt_total (hn : 0<n) (ht : Repeats n T) (hk : k≤t) :
    ∑ p∈box n, receipt t k T p = (sites T n).card * mass t k := by
  simp only [receipt]
  rw [sum_comm]
  have hh (v : Pt) : ∑ p∈box n, bit T (p+v) = (sites T n).card := by
    rw [sum_shift hn (bit T) (fun p => bit_eq.mpr (ht p)) v]
    simpa only [mul_one,bit] using tower_const n 1 T
  simp_rw [←mul_sum,hh]
  rw [←sum_mul,mul_comm]
  have he := tower_receipt hk 0
  simp [receipt,bit] at he
  rw [he]

end Broadcast.Grid
end
