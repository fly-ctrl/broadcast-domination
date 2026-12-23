import Broadcast.PriceData
/-! Signed payments are represented by positive amounts with
oriented gates. No uniqueness of the active gate is presumed. -/
namespace Broadcast.Packed

structure Gate where
  on : Nat
  off : Nat
  value : Nat

def Gate.fires (m : Nat) (g : Gate) : Bool :=
  m &&& g.on == g.on && m &&& g.off == 0

def Gate.may (l u : Nat) (g : Gate) : Bool :=
  u &&& g.on == g.on && l &&& g.off == 0

def Gate.must (l u : Nat) (g : Gate) : Bool :=
  l &&& g.on == g.on && u &&& g.off == 0

theorem Gate.might {m l u : Nat} (hl : l ≼ₘ m) (hu : m ≼ₘ u) {g : Gate}
    (h : g.fires m = true) : g.may l u = true := by
  simp only [fires,may,Bool.and_eq_true,beq_iff_eq] at h ⊢
  rw [Nat.and_comm m] at h
  rw [Nat.and_comm u]
  exact ⟨sub_iff.mp ((sub_iff.mpr h.1).trans hu),disjoint_mono hl h.2⟩

theorem Gate.force {m l u : Nat} (hl : l ≼ₘ m) (hu : m ≼ₘ u) {g : Gate}
    (h : g.must l u = true) : g.fires m = true := by
  simp only [fires,must,Bool.and_eq_true,beq_iff_eq] at h ⊢
  rw [Nat.and_comm l] at h
  rw [Nat.and_comm m]
  exact ⟨sub_iff.mp ((sub_iff.mpr h.1).trans hl),disjoint_mono hu h.2⟩

def trim (l u : Nat) : List Gate → List Gate
  | [] => []
  | g::gs => bif g.may l u then g::trim l u gs else trim l u gs

def cash (m : Nat) : List Gate → Nat
  | [] => 0
  | g::gs => bif g.fires m then g.value + cash m gs else cash m gs

def forced (l u : Nat) : List Gate → Nat
  | [] => 0
  | g::gs => bif g.must l u then g.value + forced l u gs else forced l u gs

def maxCost : List Gate → Nat
  | [] => 0
  | g::gs => g.value + maxCost gs

theorem cash_trim {m l u : Nat} (hl : l ≼ₘ m) (hu : m ≼ₘ u) (L : List Gate) :
    cash m (trim l u L) = cash m L := by
  induction L with
  | nil => rfl
  | cons g gs ih =>
    cases he : g.may l u
    · have hf : g.fires m = false :=
        Bool.eq_false_iff.mpr (fun h => by have := Gate.might hl hu h; simp [he] at this)
      simp [trim,cash,he,hf,ih]
    · simp [trim,cash,he,ih]

theorem cash_le (m : Nat) (L : List Gate) : cash m L ≤ maxCost L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    rw [cash,maxCost]
    cases g.fires m <;> simp <;> omega

theorem cash_ge {m l u : Nat} (hl : l ≼ₘ m) (hu : m ≼ₘ u) (L : List Gate) :
    forced l u L ≤ cash m L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    cases he : g.must l u
    · rw [forced,cash,he]
      cases g.fires m <;> simp <;> omega
    · rw [forced,cash,he,Gate.force hl hu he]
      exact Nat.add_le_add_left ih _

structure Swap where
  dest : Nat
  send : Gate
  recv : Gate

end Broadcast.Packed
