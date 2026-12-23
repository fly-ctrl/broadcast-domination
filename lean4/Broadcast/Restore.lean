import Broadcast.BoxDifference
import Broadcast.Threshold
import Broadcast.RawArithmetic
/-! A certified strength test from two blocks of data at a receiver.
All calculations in the evaluator use signed or natural integers. -/
open Finset
namespace Broadcast.Grid
namespace Inverse

def cubic (t : ℕ) := t*(2*t^2+1)/3
def deviation (a b reading t : ℕ) : ℤ := (b:ℤ)*reading-(a:ℤ)*cubic t
def recover (n a b : ℕ) (table : ℕ → ℕ) (t : ℕ) :=
  let u := t%n
  let e := deviation a b (table u) u
  let f := deviation a b (table (u+n)) (u+n)
  (((a:ℤ)*cubic t+e+(t/n:ℕ)*(f-e))/(b:ℤ)).toNat

variable {T : Set Pt} {n t r a b : ℕ} {p : Pt}

theorem cubic_eq (t : ℕ) : cubic t=mass t t := by
  rw [cubic,←raw_integer];omega

theorem scaled (hd : density T*b=a) (p : Pt) (t : ℕ) :
    (deviation a b (rawSignal t T p) t:ℝ)=b*signalError T p t := by
  rw [deviation,cubic_eq,signalError];push_cast;rw [←hd];ring

theorem recover_eq (hn : 0<n) (hp : AxisPeriods n T) (hb : 0<b)
    (hd : density T*b=a) {table : ℕ → ℕ} (hs : ∀ i, i<2*n → table i=rawSignal i T p)
    (t : ℕ) : recover n a b table t=rawSignal t T p := by
  let u := t%n
  let j := t/n
  have hu : u<n := Nat.mod_lt _ hn
  have ht : u+j*n=t := by unfold u j;rw [mul_comm];exact Nat.mod_add_div t n
  have he := two_blocks hp hn p u j
  rw [ht] at he
  have hnum : (a:ℤ)*cubic t+deviation a b (table u) u+
      (j:ℤ)*(deviation a b (table (u+n)) (u+n)-deviation a b (table u) u)=
      (b:ℤ)*rawSignal t T p := by
    rw [hs u (by omega),hs (u+n) (by omega)]
    apply Int.cast_injective (α:=ℝ)
    rw [Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_sub,
      scaled hd,scaled hd,cubic_eq]
    push_cast
    have hv : (b:ℝ)*signalError T p t=(b:ℝ)*rawSignal t T p-(a:ℝ)*mass t t := by
      rw [signalError,←hd];ring
    linear_combination hv-(b:ℝ)*he
  change (((a:ℤ)*cubic t+deviation a b (table u) u+
      (j:ℤ)*(deviation a b (table (u+n)) (u+n)-deviation a b (table u) u))/(b:ℤ)).toNat=_
  rw [hnum,Int.mul_ediv_cancel_left _ (by omega),Int.toNat_natCast]

end Inverse

variable {T : Set Pt} {n t r s : ℕ}

theorem Covers.strength (hv : Covers t r T) (hs : t≤s) : Covers s r T := by
  intro p
  obtain ⟨F,hf,hg⟩ := hv p
  exact ⟨F,hf,hg.trans (sum_le_sum fun _ _ => Nat.sub_le_sub_right hs _)⟩

theorem signal_monotone (T : Set Pt) (p : Pt) {t s : ℕ} (h : t≤s) :
    rawSignal t T p ≤ rawSignal s T p := by
  rw [Stride.raw_sum,Stride.raw_sum]
  refine le_trans (sum_le_sum (s:=diamond 0 t) (g:=Stride.term s T p) ?_)
    (sum_le_sum_of_subset ?_)
  · intro v _
    exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h _)
  · intro v hv;exact mem_diamond.mpr ((mem_diamond.mp hv).trans h)

theorem AxisPeriods.high (hp : AxisPeriods n T) (hn : 0<n) (he : T.Nonempty) (r : ℕ) :
    Covers (r+2*n) r T := by
  obtain ⟨x,hx⟩ := he
  intro p
  have hm := (repeats_add hp.repeats (x-p) p).mpr (by simpa)
  refine ⟨{wrap n (x-p)+p},by simpa using hm,?_⟩
  have hh := mem_box.mp (wrap_mem hn (x-p))
  rw [sum_singleton,power,dist]
  simp only [Prod.fst_add,Prod.snd_add];omega

theorem AxisPeriods.test_cell (hp : AxisPeriods n T) (hn : 0<n) :
    Covers t r T ↔ ∀ p∈box n, r≤rawSignal t T p := by
  rw [raw_iff]
  refine ⟨fun h p _ => h p,fun h p => ?_⟩
  have he := receipt_period hp.repeats t t p
  rw [receipt_raw,receipt_raw] at he
  exact (h _ (wrap_mem hn p)).trans_eq he

end Broadcast.Grid
