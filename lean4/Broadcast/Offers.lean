import Broadcast.Required
import Broadcast.QuarterRefine
import Broadcast.Receiver
/-! The exact second-line signature belongs to its cardinality
class, and also to any partial test requiring fewer active sites. -/
namespace Broadcast.Quarter
open Packed Finset

def second (m : ℕ) := selectCells
  ((range 8).filter (fun i => m.testBit i) |>.image (fun i => 7+11*i))

theorem all_second {x : ℕ} (hx : x ≼ₘ col7) : ∃ m : Fin 256, second m.val = x := by
  let b (i : ℕ) := x.testBit (11*(7+11*i))
  have h := hx.trans (col_sub.trans ones_sub)
  refine ⟨⟨Branch.mask 8 b,Branch.mask_lt 8 b⟩,?_⟩
  conv_rhs => rw [← encode_cells h]
  unfold second
  apply congrArg selectCells
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hl,hb⟩ := mem_filter.mp hj
    rw [cell_test h]
    exact (Branch.mask_bit b (mem_range.mp hl : j<8)).symm.trans hb
  · intro hi
    have he := (cell_test h).mp hi
    have hv := (mem_filter.mp hi).2
    have hq := (lane_below hx i).le
    rw [lane_col7,hv] at hq
    split at hq
    · rename_i hl
      have hj : i/11<8 := (in_inner _ |>.mp hl.1).2
      have hu : 7+11*(i/11)=i := by omega
      refine mem_image.mpr ⟨i/11,mem_filter.mpr ⟨mem_range.mpr hj,?_⟩,hu⟩
      rw [Branch.mask_bit b hj];unfold b;rwa [hu]
    · contradiction

set_option maxHeartbeats 3000000 in
theorem second_classes : ∀ m : Fin 256,
    count (second m.val) ≤ 8 ∧
    giveX (second m.val) &&& sizeAt (count (second m.val)) = giveX (second m.val) ∧
    (has (second m.val) center=false →
      giveX (second m.val) &&& inN7 = giveX (second m.val)) := by
  decide +kernel

theorem class_of {x : ℕ} (hx : x ≼ₘ col7) :
    count x ≤ 8 ∧ giveX x ≼ₘ sizeAt (count x) ∧
    (has x center=false → giveX x ≼ₘ inN7) := by
  obtain ⟨m,rfl⟩ := all_second hx
  simp only [sub_iff];exact second_classes m

theorem has_mono {x y : ℕ} (h : x ≼ₘ y) (z : ℕ) (hx : has x z=true) : has y z=true := by
  have he : x &&& z ≼ₘ y &&& z := meet_sub ((below_left _ _).trans h) (below_right _ _)
  have hu (w : ℕ) : has w z=true ↔ w &&& z ≠ 0 := by
    simp only [has,Bool.not_eq_true',Bool.eq_false_iff]
    unfold Ne;rw [Nat.beq_eq];rfl
  rw [hu] at hx ⊢
  exact fun hy => hx (Nat.eq_zero_of_le_zero (he.le.trans_eq hy))

theorem offered_lower {x j : ℕ} (hj : j ≼ₘ x) :
    giveX x ≼ₘ offered j offers := by
  rw [give_row]
  have haux (L : List Tap) :
      screen allKeys (gazeX x) L ≼ₘ offered j L := by
    induction L with
    | nil => exact .refl _
    | cons t L ih =>
      rw [offered,screen]
      have hk := (below_right (t.see (gazeX x t)) _).trans ih
      cases hi : has j t.next
      · exact hk
      have ht : gazeX x t = true := has_mono hj _ hi
      exact meet_sub (by rw [ht];exact below_left _ _) hk
  exact haux _

theorem matched_bound {a x j : ℕ} {avoid : Bool} (hx : x ≼ₘ col7)
    (hj : j ≼ₘ x) (ha : avoid=true → has x center=false) :
    gateX a &&& giveX x ≼ₘ matched a j avoid := by
  have h : gateX a &&& giveX x ≼ₘ gateX a &&& offered j offers :=
    meet_sub (below_left _ _) ((below_right _ _).trans (offered_lower hj))
  cases avoid
  · exact h
  · exact meet_sub h ((below_right _ _).trans ((class_of hx).2.2 (ha rfl)))

theorem size_bound {m lim k j : ℕ} (h : byCount m lim j k=true) {i : ℕ} (hi : i ≤ k) :
    7905 + value (m &&& sizeAt i) ≤ lim + 32*max j i := by
  induction k with
  | zero =>
    have : i=0 := by omega
    subst i
    rw [byCount,Nat.ble_eq] at h; rw [Nat.max_zero];exact h
  | succ k ih =>
    rw [byCount,Bool.and_eq_true,Nat.ble_eq] at h
    by_cases he : i=k+1
    · subst i;exact h.1
    · exact ih h.2 (by omega)

theorem loose_mask : checks.all (fun t => !t.second || t.yes==allKeys) = true := by decide +kernel

theorem gateY_mono {a k y : ℕ} (hk : k ≼ₘ y) : gateY a k ≼ₘ gateY a y := by
  rw [gate_col,gate_col]
  apply screen_lower (screen_upper _ _ _)
  intro t ht
  have hh := screen_test (a:=allKeys) (f:=gazeY a k) ht
  cases he : t.second
  · simpa [gazeY,he] using hh
  have heq := List.all_eq_true.mp loose_mask _ ht
  simp [he] at heq
  have hu : gazeY a y t = true → t.see (gazeY a y t)=allKeys := by
    intro hy;rw [hy];exact heq
  by_cases hy : gazeY a y t=true
  · rw [hu hy];exact screen_upper _ _ _
  have hne : gazeY a k t ≠ true := by
    simp only [gazeY,he,Bool.cond_true] at hy ⊢
    exact fun h => hy (has_mono hk _ h)
  rwa [show gazeY a y t = gazeY a k t by
    rw [Bool.eq_false_iff.mpr hy,Bool.eq_false_iff.mpr hne]]

theorem earned_mono {a k y : ℕ} (hk : k ≼ₘ y) (hy : y ≼ₘ row7) :
    earned a k + 32*count k ≤ earned a y + 32*count y := by
  have hv := value_mono (meet_sub ((below_left (gateY a k) (giveY a)).trans
      (gateY_mono hk)) (below_right _ _))
  have hc := count_mono hk (hy.trans (row_sub.trans ones_sub))
  change value (gateY a k &&& giveY a) - 32*count k + 32*count k ≤
    value (gateY a y &&& giveY a) - 32*count y + 32*count y
  omega

end Broadcast.Quarter
