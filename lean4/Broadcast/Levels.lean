import Broadcast.Trim
import Broadcast.Pay33
/-! Flagging both coordinates of a receiver allows a side-independent
minimum charge. The comparison runs only on admissible masks. -/
namespace Broadcast.Board.EdgeCost
open Grid Branch

def Tagged (z : Pt) : Prop :=
  -1 ≤ z.1 ∧ z.1 ≤ 1 ∧ -1 ≤ z.2 ∧ z.2 ≤ 1

def sides : List Pt := [(1,0),(-1,0),(0,1),(0,-1)]
def border : List Pt := [(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)]
def tags : List Pt := 0::border

theorem mem_tags {z : Pt} (h : Tagged z) : z ∈ tags := by
  rcases z with ⟨x,y⟩
  simp only [Tagged] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  interval_cases x <;> interval_cases y <;> decide

def checkFee (z : Pt) (i : ℕ) : Bool :=
  let b := takeFee z i
  b.dest == i && b.small && b.aligned && b.row.cost.valid

set_option maxHeartbeats 6000000 in
theorem all_fees :
    tags.all (fun z => (menu z).length == 13 && dirs.all (checkFee z)) = true := by
  decide +kernel

theorem fee_spec {z : Pt} (hz : Tagged z) {i : ℕ} (hi : i ∈ dirs) :
    (takeFee z i).dest=i ∧ (takeFee z i).small=true ∧
    (takeFee z i).aligned=true ∧ (takeFee z i).row.cost.valid=true := by
  have hv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp all_fees z (mem_tags hz))).2 i hi
  simp only [checkFee,Bool.and_eq_true,beq_iff_eq] at hv
  exact ⟨hv.1.1.1,hv.1.1.2,hv.1.2,hv.2⟩

theorem menu_eq {z : Pt} (hz : Tagged z) :
    menu z = dirs.map (takeFee z) := by
  have hl := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_fees z (mem_tags hz))).1
  refine List.ext_getElem (by simp [dirs,hl]) ?_
  intro i hi _
  simp [dirs,takeFee,List.getElem?_eq_getElem hi]

theorem fee_mem {z : Pt} (hz : Tagged z) {i : ℕ} (hi : i ∈ dirs) :
    takeFee z i ∈ menu z := by
  rw [menu_eq hz]
  exact List.mem_map.mpr ⟨i, hi, rfl⟩

def ask (z : Pt) : ℕ :=
  if z == 0 then 29952 else if z.1 == 0 || z.2 == 0 then 14335752 else 20756736

def fits (z : Pt) (i : ℕ) : Bool :=
  decide (0 ≤ z.1 * (pos i).1 ∧ 0 ≤ z.2 * (pos i).2)
def Allowed (z : Pt) (X : Bits) := ∀ i < 13, X i = true → fits z i = true
def guardMask (z : Pt) (m : ℕ) : Bool :=
  m &&& mask 13 (fits z) != m || receiver (menu z) 3 (ask z) m

theorem accept_guard {X : Bits} {z : Pt} (ha : Allowed z X)
    (h : interval (guardMask z) 13 0=true) :
    receiver (menu z) 3 (ask z) (mask 13 X)=true := by
  have aux : (mask 13 X &&& mask 13 (fits z)) = mask 13 X := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 13
    · rw [mask_bit X hi,mask_bit _ hi]
      cases hx : X i
      · rfl
      · rw [ha i hi hx]; rfl
    rw [Nat.testBit_lt_two_pow ((mask_lt 13 X).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : 13 ≤ i)))]
    rfl
  have hp := interval_ok h (mask 13 X) (mask_lt 13 X)
  simpa [guardMask,aux] using hp

def Checked (z : Pt) := interval (guardMask z) 13 0=true

theorem protected_fee {z : Pt} (hz : Tagged z) (hc : z ≠ 0 → Checked z)
    {X : Bits} (ha : Allowed z X) (hsig : 3 ≤ sig3 X) :
    ask z ≤ charge (menu z) X ∧ ∀ b ∈ menu z, X b.dest = true → b.raw X ≠ 0 := by
  by_cases he : z = 0
  · subst z; exact D33.pay_proof X hsig
  have hp := accept_guard ha (hc he)
  simp only [receiver,sig_mask,Bool.or_eq_true,decide_eq_true_eq,
    Bool.and_eq_true,List.all_eq_true] at hp
  have hp' := hp.resolve_left (Nat.not_lt_of_ge hsig)
  have eq (b : Fee) (hb : b ∈ menu z) := fee_mask (b:=b) (by
    rw [menu_eq hz] at hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    exact (fee_spec hz hi).2.1) X
  constructor
  · have he : charge (menu z) ((mask 13 X).testBit) = charge (menu z) X := by
      unfold charge
      exact congrArg List.sum (List.map_congr_left fun b hb => (eq b hb).1)
    exact he ▸ hp'.2
  · intro b hb hX
    have hb' := (eq b hb).2 ▸ hp'.1 b hb
    simpa [Fee.accept,hX] using hb'

end Broadcast.Board.EdgeCost
