import Broadcast.Original
import Broadcast.Signals
import Broadcast.FiniteGrid
/-! Relate both signal and counting conventions without changing the
tower set, restricting the receivers, or assuming a density limit. -/
open Filter Finset
open scoped ENNReal Classical
noncomputable section
namespace Broadcast.Text

theorem single_power (t : ℕ) (p q : Z) :
    signal t (place p) (place q) = (Grid.power t p q : ℝ) := Plane.power_embed t p q

theorem total_formula (t : ℕ) (T : Set Z) (p : Z) :
    Summable (fun q : T => signal t (place p) (place q.val)) ∧
    total t T p = Grid.rawSignal t T p := by
  let f := fun q : Z => signal t (place p) (place q)
  have hz : ∀ q∉Grid.nearby t T p, T.indicator f q=0 := by
    intro q hq
    by_cases h : q∈T
    · rw [Set.indicator_of_mem h]
      simp only [Grid.in_nearby,h,and_true] at hq
      dsimp only [f]
      rw [single_power, Nat.cast_eq_zero]
      unfold Grid.power Grid.dist
      unfold Grid.dist at hq
      omega
    exact Set.indicator_of_notMem h _
  refine ⟨summable_subtype_iff_indicator.mpr (summable_of_ne_finset_zero hz),?_⟩
  change (∑' q : T, f q.val) = _
  rw [_root_.tsum_subtype,tsum_eq_sum hz,←Grid.receipt_raw,Grid.receipt_sum,Nat.cast_sum]
  exact sum_congr rfl fun q hq => by
    rw [Set.indicator_of_mem (Grid.in_nearby.mp hq).2]
    dsimp only [f]
    rw [single_power]
    simp [Grid.capped,Grid.power]

theorem grid_iff (t r : ℕ) (T : Set Z) : onGrid t r T ↔ Grid.Covers t r T := by
  simp only [onGrid,Grid.raw_iff,(total_formula _ _ _).2,Nat.cast_le]

theorem upper_eq (T : Set Z) : upper T = Grid.density T := by
  have hw (n : ℕ) :
      {p ∈ T | -(n:ℤ) ≤ p.1 ∧ p.1 < n ∧ -(n:ℤ) ≤ p.2 ∧ p.2 < n} =
      (Grid.sites T n : Set Z) := by
    ext p
    simp only [Set.mem_ofPred_eq,mem_coe,Grid.mem_sites,Grid.mem_box]
    tauto
  simp only [upper,hw,Set.ncard_coe_finset,Grid.density]
  rfl

theorem local_iff (T : Set R) :
    (∀ b : ℝ, {p ∈ T | |p.1|≤b ∧ |p.2|≤b}.Finite) ↔ Plane.Local T := by
  constructor
  · intro h n _
    refine (h n).subset ?_
    rintro p ⟨hp,hw⟩
    rw [Plane.square_mem] at hw
    exact ⟨hp,abs_le.mpr ⟨hw.1.1,hw.1.2.le⟩,abs_le.mpr ⟨hw.2.1,hw.2.2.le⟩⟩
  · intro h b
    refine (h (|b|+1) (by positivity)).subset ?_
    rintro p ⟨hp,hx,hy⟩
    refine ⟨hp,Plane.square_mem.mpr ?_⟩
    rw [abs_le] at hx hy
    have := le_abs_self b
    constructor <;> constructor <;> linarith

theorem plane_summable {T : Set R} {t : ℝ} (hl : Plane.Local T) (ht : 0≤t) (p : R) :
    Summable (fun q : T => signal t p q.val) := by
  let n := |p.1|+|p.2|+1
  have hn : 0≤n := by unfold n;positivity
  have hw : p∈Plane.square n := by
    rw [Plane.square_mem];dsimp [n]
    constructor <;> constructor <;> linarith [neg_le_abs p.1,neg_le_abs p.2,le_abs_self p.1,
      le_abs_self p.2,abs_nonneg p.1,abs_nonneg p.2]
  exact summable_subtype_iff_indicator.mpr (Plane.window_total hl ht hn hw).1

theorem plane_iff {t : ℝ} (ht : 0≤t) (r : ℝ) (T : Set R) :
    inPlane t r T ↔ Plane.Local T ∧ Plane.Covers t r T := by
  unfold inPlane
  rw [local_iff]
  apply and_congr_right
  intro hl
  rw [Plane.covers_iff_tsum hl ht]
  exact forall_congr' fun p => by
    change (r≤∑' q : T, Plane.power t p q.val) ↔ _
    rw [_root_.tsum_subtype]

theorem upperPlane_eq (T : Set R) : upperPlane T = Plane.density T := by
  have hw (n : ℝ) :
      {p ∈ T | -n ≤ p.1 ∧ p.1 < n ∧ -n ≤ p.2 ∧ p.2 < n} = T ∩ Plane.square n := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Plane.square_mem,and_assoc]
  simp only [upperPlane,hw,Plane.density,Plane.ratio,Plane.count]

theorem board_eq (m n : ℕ) : board m n = (Board.ground m n : Set Z) := by
  ext p
  simp [board,Board.mem_ground,and_assoc]

theorem raw_finite (t : ℕ) (S : Finset Z) (p : Z) :
    total t S p = ((∑ q∈S, Grid.power t p q : ℕ) : ℝ) := by
  rw [(total_formula _ _ _).2,←(Grid.all_towers _ _ _).2]
  have hz : ∀ q∉S, (S : Set Z).indicator (Grid.power t p) q = 0 :=
    fun _ h => Set.indicator_of_notMem h _
  rw [tsum_eq_sum hz]
  exact congrArg Nat.cast (sum_congr rfl fun q h => Set.indicator_of_mem h _)

theorem board_iff (m n k : ℕ) :
    k∈boardCosts m n ↔ ∃ S, Board.Cover m n S ∧ S.card=k := by
  constructor
  · rintro ⟨T,hs,hk,hc⟩
    rw [board_eq] at hs hc
    have hf := (finite_toSet _).subset hs
    refine ⟨hf.toFinset,⟨?_,?_⟩,?_⟩
    · exact fun p hp => hs (hf.mem_toFinset.mp hp)
    · intro p hp
      have h := hc p hp
      rw [←hf.coe_toFinset,raw_finite] at h
      exact_mod_cast h
    · simpa only [Set.ncard_eq_toFinset_card T hf] using hk
  · rintro ⟨S,⟨hi,hs⟩,rfl⟩
    refine ⟨S,?_,Set.ncard_coe_finset _,?_⟩
    · rw [board_eq];exact fun p hp => hi hp
    · intro p hp
      rw [board_eq] at hp
      rw [raw_finite]
      exact_mod_cast hs p hp

theorem board_least (m n : ℕ) : IsLeast (boardCosts m n) (Board.gamma 3 3 m n) :=
  ⟨(board_iff _ _ _).mpr (Board.realized m n),fun k hk => by
    obtain ⟨S,hs,rfl⟩ := (board_iff _ _ _).mp hk
    exact Board.gamma_le hs⟩

end Broadcast.Text
end
