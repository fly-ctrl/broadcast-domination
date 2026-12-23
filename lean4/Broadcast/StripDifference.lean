import Broadcast.Receipts
/-! Section 16 in physical space. The signal difference with stride n
is the signal in a central strip. Repeating in the other direction
leaves a square. We keep a zero outer shell so t=0 needs no exception. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid
namespace Stride
open Raw

def out (n : ℕ) (i : ℤ) := if i<0 then i-n else i+n
def back (n : ℕ) (i : ℤ) := if i<0 then i+n else i-n
def inBand (n : ℕ) (i : ℤ) := -(n:ℤ) ≤ i ∧ i < n
def col (n : ℕ) (v : Pt) := inBand n v.1
def pick (dir : Bool) (v : Pt) := if dir then v.2 else v.1
def push (dir : Bool) (f : ℤ → ℤ) (v : Pt) :=
  if dir then (v.1,f v.2) else (f v.1,v.2)
def morph (dir : Bool) (n : ℕ) (v : Pt) := push dir (out n) v
def pull (dir : Bool) (n : ℕ) (v : Pt) := push dir (back n) v
def term (t : ℕ) (T : Set Pt) (p v : Pt) := kernel t v*bit T (p+v)
def middle (n t : ℕ) (T : Set Pt) (p : Pt) :=
  ∑ v∈(diamond 0 t).filter (col n),term t T p v

variable {T : Set Pt} {n t : ℕ} {C : Pt → Prop} {b : Bool}

theorem raw_sum (t : ℕ) (T : Set Pt) (p : Pt) :
    rawSignal t T p=∑ v∈diamond 0 t,term t T p v := by
  apply sum_subset
  · intro v hv
    simp [radius] at hv ⊢;omega
  · intro v hv ho
    simp [radius] at ho
    have he : kernel t v=0 := by rw [kernel,power,Shell.symm];omega
    simp [he]

theorem outward (b : Bool) {v : Pt} (h : v∈diamond 0 t) :
    morph b n v ∈ diamond 0 (t+n) ∧ ¬inBand n (pick b (morph b n v)) ∧
    pull b n (morph b n v)=v := by
  cases b <;> simp [morph,pull,push,pick,out,back,dist,inBand,Prod.ext_iff] at * <;>
    split_ifs <;> omega

theorem inward {v : Pt} (h : v∈diamond 0 (t+n)) (hi : ¬inBand n (pick b v)) :
    pull b n v∈diamond 0 t ∧ morph b n (pull b n v)=v := by
  cases b <;> simp [morph,pull,push,pick,out,back,dist,inBand,Prod.ext_iff] at * <;>
    split_ifs <;> omega

theorem kept (h : AxisPeriods n T) (p v : Pt) (b : Bool) :
    term (t+n) T p (morph b n v)=term t T p v := by
  have he : kernel (t+n) (morph b n v)=kernel t v := by
    cases b <;> simp [kernel,power,dist,morph,push,out] <;> split <;> omega
  rw [term,term,he]
  apply congrArg (kernel t v * ·)
  apply bit_eq.mpr
  have hx : IsPeriod T (morph b n v-v) := by
    obtain ⟨i,j⟩ := v
    cases b
    · by_cases hv : i<0
      · simpa [morph,push,out,hv] using h.1.neg
      · simpa [morph,push,out,hv] using h.1
    · by_cases hv : j<0
      · simpa [morph,push,out,hv] using h.2.neg
      · simpa [morph,push,out,hv] using h.2
  simpa [add_assoc] using hx (p+v)

theorem slice (h : AxisPeriods n T) (t : ℕ) (b : Bool) (C : Pt → Prop) (p : Pt)
    (he : ∀ v, C (morph b n v) ↔ C v) :
    (∑ v∈(diamond 0 (t+n)).filter C,term (t+n) T p v) =
    (∑ v∈((diamond 0 (t+n)).filter C).filter (fun v => inBand n (pick b v)),
      term (t+n) T p v) + ∑ v∈(diamond 0 t).filter C,term t T p v := by
  rw [←sum_filter_add_sum_filter_not ((diamond 0 (t+n)).filter C)
    (fun v => inBand n (pick b v))]
  congr 1
  symm
  refine sum_bij' (fun x _ => morph b n x) (fun x _ => pull b n x) ?_ ?_ ?_ ?_
    (fun x _ => (kept h p x b).symm)
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    obtain ⟨ha,hb,_⟩ := outward (n:=n) b h₁
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha,(he x).mpr h₂⟩,hb⟩
  · intro x hx
    simp only [mem_filter] at hx
    obtain ⟨ha,hb⟩ := inward hx.1.1 hx.2
    exact mem_filter.mpr ⟨ha,(he _).mp (by rw [hb];exact hx.1.2)⟩
  · intro x hx;exact (outward b (mem_filter.mp hx).1).2.2
  · intro x hx;simp only [mem_filter] at hx;exact (inward hx.1.1 hx.2).2

theorem first_diff (h : AxisPeriods n T) (t : ℕ) (p : Pt) :
    rawSignal (t+n) T p=middle n (t+n) T p+rawSignal t T p := by
  rw [raw_sum,raw_sum]
  unfold middle col
  simpa [pick] using slice h t false (fun _ => True) p (by simp)

theorem second_diff (h : AxisPeriods n T) (t : ℕ) (p : Pt) :
    middle n (t+n+n) T p=(∑ v∈box n, term (t+n+n) T p v)+middle n (t+n) T p := by
  have hs := slice h (t+n) true (col n) p (by simp [col,morph,push])
  have he : ((diamond 0 (t+n+n)).filter (col n)).filter
      (fun v => inBand n (pick true v)) = box n := by
    ext v;simp [col,pick,inBand,mem_box,dist];omega
  rw [he] at hs;exact hs

end Stride
end Broadcast.Grid
end
