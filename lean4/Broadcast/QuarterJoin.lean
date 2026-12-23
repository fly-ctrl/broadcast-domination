import Broadcast.QuarterCost
/-! Opposite descriptions of the same interface. Check the positions
of the probes themselves, independently of the proposed price table.
The potential then telescopes on going around all four corners. -/
namespace Broadcast.Quarter
open Finset Packed Grid Board

theorem screen_congr (a : ℕ) (L : List Tap) (f g : Tap → Bool)
    (he : ∀ t∈L, f t=g t) : screen a f L=screen a g L := by
  induction L with
  | nil => rfl
  | cons t l ih =>
    rw [screen,screen,he t (.head _),ih (fun s hs => he s (.tail _ hs))]

theorem test_cell {s : Finset ℕ} {i : ℕ} (hi : i∈s) (f : ℕ → Pt) (S : Finset Pt) :
    has (selectCells (s.filter fun j => f j∈S)) (atom i)=true ↔ f i∈S := by
  rw [has_atom,selected_bit]
  simp [hi]

def joined (t : Tap) := decide (∃ i ∈ field, t.next=atom i ∧
  ∃ j ∈ field, t.prev=atom j ∧
    (if t.second then j∈bandY ∧ rot (pointY j)=point i else rot (point j)=point i))
def supplied (t : Tap) := decide (t.second=false ∧ ∃ i ∈ bandX, t.next=atom i ∧
  ∃ j ∈ field, t.prev=atom j ∧ rot (point j)=pointX i)

set_option maxHeartbeats 1600000 in
theorem interface : checks.all joined=true ∧ offers.all supplied=true := by
  decide +kernel

theorem gates (S : Finset Pt) :
    gateY (tile S) (extraY S)=gateX (tile (turn S)) := by
  rw [gate_col,gate_row]
  apply screen_congr
  intro t ht
  have hh := List.all_eq_true.mp interface.1 t ht
  rw [joined,decide_eq_true_eq] at hh
  obtain ⟨i,hi,he,j,hj,he',hu⟩ := hh
  rw [gazeY,gazeX,he,he']
  apply Bool.eq_iff_iff.mpr
  cases hb : t.second
  · simp only [hb,Bool.false_eq_true,if_false] at hu
    unfold tile
    rw [Bool.cond_false,test_cell hj point S,test_cell hi point (turn S),←hu,turn_mem]
  · rw [hb,if_pos rfl] at hu
    unfold tile extraY
    rw [Bool.cond_true,test_cell hu.1 pointY S,test_cell hi point (turn S),←hu.2,turn_mem]

theorem gives (S : Finset Pt) :
    giveY (tile S)=giveX (extraX (turn S)) := by
  rw [give_col,give_row]
  apply screen_congr
  intro t ht
  have hh := List.all_eq_true.mp interface.2 t ht
  rw [supplied,decide_eq_true_eq] at hh
  obtain ⟨hb,i,hi,he,j,hj,he',hu⟩ := hh
  rw [gazeY,gazeX,he,he',hb,Bool.cond_false]
  apply Bool.eq_iff_iff.mpr
  unfold tile extraX
  rw [test_cell hj point S,test_cell hi pointX (turn S),←hu,turn_mem]

def debit (S : Finset Pt) := charged (tile S) (extraX S)

theorem telescope {S : Finset Pt} (hv : Cover 16 16 S) :
    earned (tile S) (extraY S) = debit (turn S) := by
  change value (gateY (tile S) (extraY S) &&& giveY (tile S)) - 32 * count (extraY S) = _
  rw [gates,gives,same_number hv]; rfl

theorem cycle_bill {S : Finset Pt} (hv : Cover 16 16 S) (hc : dfsAt 82 0 board allKeys=true) :
    7905+debit S ≤ 32*cost S+debit (turn S) := by
  have hh := local_bill (from_board hv) hc
  rw [telescope hv] at hh
  exact hh

theorem required16 {S : Finset Pt} (hv : Cover 16 16 S)
    (hc : dfsAt 82 0 board allKeys=true) : 53 ≤ S.card := by
  have h0 := cycle_bill hv hc
  have h1 := cycle_bill (turn_cover hv) hc
  have h2 := cycle_bill (turn_cover (turn_cover hv)) hc
  have h3 := cycle_bill (turn_cover (turn_cover (turn_cover hv))) hc
  rw [turn_cycle] at h3
  have := bill_sum hv
  omega

end Broadcast.Quarter
