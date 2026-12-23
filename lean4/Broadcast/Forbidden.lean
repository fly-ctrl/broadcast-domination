import Broadcast.Snap
import Broadcast.Orbit
import Broadcast.PairData
/-! The first cull at strength four. A forbidden central displacement
is forbidden between *any* two occupied sites of the same star. -/
namespace Broadcast.Packed
open Grid

def Blocked (r : ℕ) (v : Pt) : Prop :=
  v ≠ 0 ∧ (if r=3 then Grid.dist 0 v ≤ 4 else v.1.natAbs ≤ 1 ∧ v.2.natAbs ≤ 1)
instance (r : ℕ) (v : Pt) : Decidable (Blocked r v) := by unfold Blocked; infer_instance

def forbidden (r : ℕ) := word (allIDs.filter fun k => decide (Blocked r (coord k)))

def Clean (r m : ℕ) := ∀ i, m.testBit i = true → ¬Blocked r (coord i)
def Spaced (r m : ℕ) := ∀ i j, m.testBit i=true → m.testBit j=true →
  ¬Blocked r (coord j-coord i)

variable {r m n : ℕ}

theorem coord_short {v : Pt} (hv : Blocked r v) : ∃ i ∈ allIDs, coord i = v := by
  obtain ⟨x,y⟩ := v
  have ha : x.natAbs + y.natAbs ≤ 4 := by
    unfold Blocked at hv; simp [Grid.dist] at hv; split at hv <;> omega
  have he : ∀ i j : Fin 9, let p : Pt := ((i:ℕ)- (4:ℤ),(j:ℕ)-(4:ℤ))
      p.1.natAbs+p.2.natAbs > 4 ∨ allIDs.any (fun k => coord k == p) = true := by decide +kernel
  specialize he ⟨(x+4).toNat,by omega⟩ ⟨(y+4).toNat,by omega⟩
  dsimp only at he
  rw [show (((x+4).toNat:ℤ)-4)=x by omega,show (((y+4).toNat:ℤ)-4)=y by omega] at he
  obtain ⟨i,hi,hh⟩ := List.any_eq_true.mp (he.resolve_left (not_lt.mpr ha))
  exact ⟨_,hi,beq_iff_eq.mp hh⟩

theorem clean_mask (hm : m ≼ₘ big) (h : m &&& forbidden r = 0) : Clean r m := by
  intro i hi hh
  have hx : i ∈ allIDs := (test_word ..).mp (by rw [big_ids]; exact hm _ hi)
  have hf : (forbidden r).testBit i=true :=
    (test_word ..).mpr (List.mem_filter.mpr ⟨hx,decide_eq_true hh⟩)
  have := congrArg (fun a : ℕ => a.testBit i) h
  simp [hi,hf] at this

def Move (s : Bool) (p : Pt) : Pt := if s then (p.2,p.1) else (-p.1,p.2)

theorem block_move (s : Bool) (p : Pt) : Blocked r (Move s p) ↔ Blocked r p := by
  obtain ⟨x,y⟩ := p
  cases s <;> by_cases h : r=3 <;> simp [Move,Blocked,h,Grid.dist,Prod.ext_iff] <;> omega

theorem diff_move (s : Bool) (p q : Pt) : Move s p - Move s q = Move s (p-q) := by
  cases s <;> ext <;> simp [Move]
  omega

def Matches (s : Bool) (w : Wiring) :=
  w.all (fun z => coord z.1 == Move s (coord z.2)) = true
instance (s : Bool) (w : Wiring) : Decidable (Matches s w) := by unfold Matches; infer_instance

theorem map_one : Matches true m1.wires := by decide +kernel
theorem map_two : Matches false m2.wires := by decide +kernel

theorem Rel.source {s : Bool} {w : Wiring} (h : Rel w m n) (hw : Full w big)
    (hg : Matches s w) (hn : n ≼ₘ big) {i} (hi : n.testBit i=true) :
    ∃ j, m.testBit j=true ∧ coord i = Move s (coord j) := by
  obtain ⟨j,hj⟩ := hw.hit (hn _ hi)
  exact ⟨j,by rwa [← h _ _ hj],beq_iff_eq.mp (List.all_eq_true.mp hg _ hj)⟩

theorem Rel.clean {s : Bool} {w : Wiring} (h : Rel w m n) (hw : Full w big)
    (hg : Matches s w) (hn : n ≼ₘ big) (hc : Clean r m) : Clean r n := by
  intro i hi
  obtain ⟨j,hj,he⟩ := h.source hw hg hn hi
  rw [he,block_move]
  exact hc _ hj

theorem Rel.spaced {s : Bool} {w : Wiring} (h : Rel w m n) (hw : Full w big)
    (hg : Matches s w) (hn : n ≼ₘ big) (hc : Spaced r m) : Spaced r n := by
  intro i j hi hj
  obtain ⟨a,ha,he⟩ := h.source hw hg hn hi
  obtain ⟨b,hb,he'⟩ := h.source hw hg hn hj
  rw [he,he',diff_move,block_move]
  exact hc _ _ ha hb

theorem Reach.inverse (h : Reach m n) (hm : m ≼ₘ big) : Reach n m := by
  induction h with
  | same => exact .same
  | @next u v hg he _ ih =>
    have hu : u ≼ₘ big := by cases hg with
      | same => exact hm
      | next _ _ hh => exact hh
    apply Reach.trans (n:=u) _ ih
    exact .next .same (he.imp (fun h => h.back first_motion.2.2) (fun h => h.back second_motion.2.2)) hu

theorem Reach.clean (h : Reach m n) (hc : Clean r m) : Clean r n := by
  induction h with
  | same => exact hc
  | next _ he hn ih =>
    exact he.elim (fun h => h.clean first_motion.2.1 map_one hn ih)
      (fun h => h.clean second_motion.2.1 map_two hn ih)

theorem Reach.spaced (h : Reach m n) (hc : Spaced r m) : Spaced r n := by
  induction h with
  | same => exact hc
  | next _ he hn ih =>
    exact he.elim (fun h => h.spaced first_motion.2.1 map_one hn ih)
      (fun h => h.spaced second_motion.2.1 map_two hn ih)

theorem spaced_of_clean {T : Set Pt} (h : ∀ p ∈ T, Clean r (photo big T p)) (p : Pt) :
    Spaced r (photo big T p) := by
  have hs : photo big T p ≼ₘ big := below_right _ _
  intro i j hi hj hd
  obtain ⟨k,hk,h₀⟩ := coord_short hd
  have hk' : big.testBit k=true := by rw [← big_ids,test_word]; exact hk
  have ha := (photo_bit (Below.refl big) (hs _ hi)).mp hi
  have hb := (photo_bit (Below.refl big) (hs _ hj)).mp hj
  apply h _ ha k _ (h₀ ▸ hd)
  rw [photo_bit (Below.refl big) hk',h₀]; convert hb using 1; abel

end Broadcast.Packed
