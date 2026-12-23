import Broadcast.Gates
import Broadcast.Bridge

/-! From packed binary words to actual square-grid stencils. All
coordinate equalities in a stencil are verified, including the
carries across the ends of rows in a linear address. -/
namespace Broadcast.Packed
open Grid

def coord (i : ℕ) : Pt := (↑((i/6)%13) - (6:ℤ), ↑(i/6/13) - (6:ℤ))

def offset (i : ℕ) : Pt :=
  (↑((i/6+3)%13) - (6:ℤ), ↑((i/6+3)/13) - (3:ℤ))

def capture (u : ℕ) (f : ℕ → Pt) (X : Config) :=
  Branch.mask 1024 (fun i => X (f i)) &&& u

def cluster (X : Config) := capture big coord X
def lens (X : Config) := capture small offset X
def vicinity : Finset Pt := (localIDs.map offset).toFinset

theorem bounded_ids :
    allIDs.all (· < 1024) = true ∧ localIDs.all (· < 1024) = true := by decide +kernel

theorem read_bit {u : ℕ} {L : List ℕ} (hw : word L = u) (hl : L.all (· < 1024) = true)
    (f : ℕ → Pt) (X : Config) {i : ℕ} (hi : i ∈ L) :
    (capture u f X).testBit i = X (f i) := by
  have he := of_decide_eq_true (List.all_eq_true.mp hl i hi)
  have ha := (test_word L i).mpr hi
  rw [hw] at ha
  rw [capture,Nat.testBit_and,Branch.mask_bit _ he,ha,Bool.and_true]

theorem cluster_bit (X : Config) {i : ℕ} (hi : i ∈ allIDs) :
    (cluster X).testBit i = X (coord i) := read_bit big_ids bounded_ids.1 _ _ hi

theorem lens_bit (X : Config) {i : ℕ} (hi : i ∈ localIDs) :
    (lens X).testBit i = X (offset i) := read_bit small_ids bounded_ids.2 _ _ hi

theorem cluster_sub (X : Config) : cluster X ≼ₘ big := below_right _ _
theorem lens_sub (X : Config) : lens X ≼ₘ small := below_right _ _

theorem center_bit (X : Config) : (cluster X).testBit 504 = X 0 := by
  rw [cluster_bit X (by decide +kernel),show coord 504 = 0 by decide +kernel]

theorem vicinity_complete (d : Pt) (h : 0 < power 4 0 d) : d ∈ vicinity := by
  obtain ⟨x,y⟩ := d
  simp [power,Grid.dist] at h
  have hx : -3 ≤ x := by omega
  have hx' : x ≤ 3 := by omega
  have hy : -3 ≤ y := by omega
  have hy' : y ≤ 3 := by omega
  interval_cases x <;> interval_cases y <;> first | omega | decide +kernel

set_option exponentiation.threshold 1024 in
theorem weights : (localIDs.map offset).Nodup ∧
    localIDs.all (fun i => weight i == power 4 0 (offset i)) = true := by decide +kernel

theorem geometric_signal (X : Config) : localSig 4 vicinity X = sig (lens X) := by
  rw [dot (lens_sub X),localSig,vicinity,List.sum_toFinset _ weights.1,List.map_map,tally]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have he := List.all_eq_true.mp weights.2 i hi
  rw [beq_iff_eq] at he
  simp only [Function.comp_apply,he,lens_bit X hi]

set_option maxHeartbeats 1500000 in
theorem positions : localIDs.all (fun d => localIDs.all (fun i =>
    big.testBit (504-d+i) && coord (504-d+i) == -offset d + offset i)) = true := by
  decide +kernel

attribute [local irreducible] sig weight cluster lens big small

theorem windows {d : Row} {R : List Row} (hl : Layout R) (hd : d ∈ R) (X : Config) :
    extract (cluster X) d.pos = lens (view X (-offset d.id)) := by
  have hp := List.all_eq_true.mp hl.2.1 d hd
  simp only [Bool.and_eq_true,beq_iff_eq] at hp
  have hh : d.id ∈ localIDs := hl.1 ▸ List.mem_map_of_mem hd
  have he : 504-d.id = d.pos := by omega
  have hs := ext_small (cluster X) d.pos
  have ht := lens_sub (view X (-offset d.id))
  rw [← small_ids] at hs ht
  apply ext_word hs ht
  intro i hi
  have hx := List.all_eq_true.mp (List.all_eq_true.mp positions d.id hh) i hi
  rw [he,Bool.and_eq_true,beq_iff_eq] at hx
  have hu := (test_word _ _).mp (big_ids.symm ▸ hx.1)
  have hv := (test_word _ _).mpr hi
  rw [small_ids] at hv
  rw [lens_bit _ hi,extract,Nat.testBit_and,hv,Bool.and_true,Nat.testBit_shiftRight,
    cluster_bit _ hu,hx.2]
  rfl

theorem supplied {P : Problem} (h : P.Valid) {X : Config} (hs : Supplied 4 P.a.r vicinity X)
    (hx : X 0 = true) : P.Good (cluster X) := by
  refine ⟨(center_bit X).trans hx,fun d hd => ?_⟩
  rw [windows h.2.2 hd,← geometric_signal]
  exact hs _

end Broadcast.Packed
