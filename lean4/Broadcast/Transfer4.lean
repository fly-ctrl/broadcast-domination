import Broadcast.Address

/-! Prove that the incoming flow at a tower is precisely the outgoing
flow at the indicated translate. The guard rejects spurious addresses
that would wrap between rows of a packed mask. -/
namespace Broadcast.Packed
open Grid

def compatible (q i : ℕ) : Bool :=
  let j := i+504-q
  q ≤ i+504 && big.testBit j && coord i == coord q + coord j

def allowed (q : ℕ) := word (allIDs.filter (compatible q))

def Swap.aligned (e : Swap) : Bool :=
  e.send.value == e.recv.value &&
  e.send.on.testBit 504 &&
  (e.send.on ||| e.send.off) &&& allowed e.dest == (e.send.on ||| e.send.off) &&
  e.send.on <<< 504 == e.recv.on <<< e.dest &&
  e.send.off <<< 504 == e.recv.off <<< e.dest

theorem same_at {i q : ℕ} (h : (allowed q).testBit i = true) (X : Config) :
    (cluster (view X (-coord q))).testBit i = (cluster X).testBit (i+504-q) := by
  rw [allowed,test_word,List.mem_filter] at h
  have hx := h.2
  simp only [compatible,Bool.and_eq_true,beq_iff_eq] at hx
  have hj : i+504-q ∈ allIDs := by rw [← test_word,big_ids]; exact hx.1.2
  rw [cluster_bit _ h.1,cluster_bit _ hj,view,hx.2,neg_add_cancel_left]

theorem slide {q a b : ℕ} (ha : a ≼ₘ allowed q) (he : a <<< 504 = b <<< q) (X : Config) :
    (cluster (view X (-coord q)) &&& a) <<< 504 = (cluster X &&& b) <<< q := by
  rw [Nat.shiftLeft_and_distrib,Nat.shiftLeft_and_distrib,← he]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and,Nat.testBit_and]
  cases hk : (a <<< 504).testBit k
  · simp
  · rw [Bool.and_true,Bool.and_true]
    have hk' := he ▸ hk
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hk hk'
    have hp := same_at (ha _ hk.2) X
    rw [Nat.sub_add_cancel hk.1] at hp
    rw [Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,hp,decide_eq_true hk.1,decide_eq_true hk'.1]

theorem shift_eq {a b i : ℕ} : a <<< i = b <<< i ↔ a = b := by
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,mul_left_inj' (by positivity)]

theorem slide_iff {q a b c d : ℕ} (ha : a ≼ₘ allowed q) (he : a <<< 504 = b <<< q)
    (hc : c <<< 504 = d <<< q) (X : Config) :
    cluster (view X (-coord q)) &&& a = c ↔ cluster X &&& b = d := by
  rw [← shift_eq (i := 504),slide ha he,hc,shift_eq]

def Swap.bill (e : Swap) : Bill := ⟨coord e.dest,fun X => e.send.payment (cluster X)⟩

theorem Swap.transport {e : Swap} (h : e.aligned = true) (X : Config) :
    e.bill.amount (view X (-e.bill.dir)) = e.recv.payment (cluster X) := by
  simp only [aligned,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hv,_⟩,ha⟩,hon⟩,hoff⟩ := h
  have hu := sub_iff.mpr ha
  have hf : e.send.fires (cluster (view X (-coord e.dest))) = e.recv.fires (cluster X) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Gate.fires,Bool.and_eq_true,beq_iff_eq]
    exact and_congr (slide_iff ((join_left _ _).trans hu) hon hon X)
      (slide_iff ((join_right _ _).trans hu) hoff (by simp) X)
  simp only [bill,Gate.payment,hf,hv]

theorem cash_paid (E : List Swap) (X : Config) :
    paid (E.map Swap.bill) X = cash (cluster X) (E.map Swap.send) := by
  simp only [cash_sum,paid,List.map_map,Function.comp_def,Swap.bill]

theorem cash_got {E : List Swap} (h : E.all Swap.aligned = true) (X : Config) :
    got (E.map Swap.bill) X = cash (cluster X) (E.map Swap.recv) := by
  simp only [cash_sum,got,List.map_map,Function.comp_def]
  exact congrArg List.sum (List.map_congr_left fun e he => Swap.transport (List.all_eq_true.mp h e he) X)

theorem cash_away {E : List Swap} (h : E.all Swap.aligned = true) {X : Config}
    (hx : X 0 = false) : paid (E.map Swap.bill) X = 0 := by
  rw [cash_paid,cash_sum,List.map_map]
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
  have hh := List.all_eq_true.mp h e he
  simp only [Swap.aligned,Bool.and_eq_true] at hh
  have hz : e.send.fires (cluster X) = false := by
    apply Bool.eq_false_iff.mpr
    intro h'
    simp only [Gate.fires,Bool.and_eq_true,beq_iff_eq] at h'
    rw [Nat.and_comm] at h'
    have hh' := sub_iff.mpr h'.1 504 hh.1.1.1.2
    simp [center_bit,hx] at hh'
  simp [Gate.payment,hz]

end Broadcast.Packed
