import Broadcast.EdgeNet
/-! In a normal frame all cells of the radius-four diamond stay
strictly clear of the two far sides, except possibly at distance four.
Only receivers (at most two steps away) use the boundary flags. -/
namespace Broadcast.Board.EdgeCost
open Grid Branch

theorem pos_bound (i : ℕ) :
    -4 ≤ (pos i).1 ∧ (pos i).1 ≤ 4 ∧ -4 ≤ (pos i).2 ∧ (pos i).2 ≤ 4 := by
  by_cases h : i < 41
  · have hh : ∀ i : Fin 41, -4 ≤ (pos i.val).1 ∧ (pos i.val).1 ≤ 4 ∧
        -4 ≤ (pos i.val).2 ∧ (pos i.val).2 ≤ 4 := by decide +kernel
    exact hh ⟨i,h⟩
  · have he : locations[i]?=none := List.getElem?_eq_none (by exact show 41 ≤ i by omega)
    simp [pos,he]

theorem dir_bound {i : ℕ} (hi : i ∈ dirs) :
    -2 ≤ (pos i).1 ∧ (pos i).1 ≤ 2 ∧ -2 ≤ (pos i).2 ∧ (pos i).2 ≤ 2 := by
  have hh : ∀ i : Fin 13, -2 ≤ (pos i.val).1 ∧ (pos i.val).1 ≤ 2 ∧
      -2 ≤ (pos i.val).2 ∧ (pos i.val).2 ≤ 2 := by decide +kernel
  exact hh ⟨i,List.mem_range.mp hi⟩

def Capped (d : Frame) (a b : ℤ) :=
  Normal d ∧ a=min d.L 4 ∧ b=min d.B 4

variable {d : Frame} {a b : ℤ} {X : Config}
theorem margins (hd : Capped d a b) : 4 ≤ d.R ∧ 4 ≤ d.U ∧ 0 ≤ b ∧ b ≤ a ∧ a ≤ 4 := by
  simp [Capped,Normal,Regular,Inside] at hd
  omega

theorem inside_iff (hd : Capped d a b) {i : ℕ} (hi : i ∈ dirs) :
    Inside d (-pos i) ↔ (pos i).1 ≤ a ∧ (pos i).2 ≤ b := by
  have := dir_bound hi
  have h := margins hd
  simp only [Inside,Prod.fst_neg,Prod.snd_neg,hd.2.1,hd.2.2]
  omega

theorem local_tag (hd : Capped d a b) {i : ℕ} (hi : i ∈ dirs) :
    tag (move d (-pos i)) = localTag a b i := by
  have := dir_bound hi
  have h := margins hd
  simp only [tag,sign,move,Prod.fst_neg,Prod.snd_neg,localTag,hd.2.1,hd.2.2,Prod.mk.injEq]
  constructor <;> split_ifs <;> omega

theorem supported (hd : Capped d a b) (hX : FitsBoard d X) :
    Supported (active a b) (bits X) := by
  intro i hi
  have hh := pos_bound i
  have hu := hX.1 (pos i) hi
  simp only [Inside] at hu
  simp only [active,decide_eq_true_eq,hd.2.1,hd.2.2]
  omega

theorem cap_net (hd : Capped d a b) (X : Config) :
    net d X = baseNet X * 330 + wallNet Xaxis a X + wallNet Yaxis b X := by
  obtain ⟨hr,hu,_⟩ := margins hd
  rw [net,net_far (v:=-Xaxis) (by decide) hr,net_far (v:=-Yaxis) (by decide) hu,
    net_cap (v:=Xaxis) (by decide),net_cap (v:=Yaxis) (by decide),hd.2.1,hd.2.2,add_zero,add_zero]

theorem problem_well (a b : ℤ) : (problem a b).Well := by
  intro u hu
  change u ∈ (receivers a b).map (rowAt a b) at hu
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  have ht : Tagged (localTag a b i) := by
    simp only [localTag,Tagged]; split_ifs <;> decide
  have hv := (fee_spec ht (List.mem_filter.mp hi).1).2.2.2
  exact (trim_top (active a b) _ hv _).1

theorem row_account (hd : Capped d a b) (hX : FitsBoard d X) (hx : X 0=true)
    {i : ℕ} (hi : i ∈ receivers a b) :
    (rowAt a b i).read (bits X) = billAt d X i + 1 := by
  obtain ⟨hi,hp⟩ := List.mem_filter.mp hi
  have hy := (inside_iff hd hi).mpr (of_decide_eq_true hp)
  have hz := tag_ok (move d (-pos i))
  have hf := fee_spec hz hi
  have hc := (protected_fee hz (guarded hz) (allowed_frame hX (-pos i)) (hX.2 _ hy)).2
    _ (fee_mem hz hi) (by simp [hf.1,bits,view,hx])
  have he := Fee.aligned_read hf.2.2.1 X
  rw [hf.1] at he
  simp only [rowAt,← local_tag hd hi,billAt,if_pos hy,quote,Fee.charge,hf.1,trimRow,Row.read,
    trim_read (supported hd hX)]
  unfold Row.read at he
  rw [he,code,beq_eq_false_iff_ne.mpr hc]
  simp [bits,view,hx]

theorem sum_inside {α : Type*} (L : List α) (p : α → Bool) (f : α → ℕ)
    (hz : ∀ i ∈ L, p i=false → f i=0) :
    ((L.filter p).map f).sum = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    specialize ih fun i hi => hz _ (List.mem_cons_of_mem a hi)
    rw [List.filter_cons]
    cases ha : p a
    · simp [ih,hz a (by simp) ha]
    · simp [ih]

theorem plus_count {α : Type*} (L : List α) (f : α → ℕ) :
    0 ∉ L.map (fun i => f i+1) ∧ (L.map (fun i => f i+1)).sum = (L.map f).sum + L.length := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.mem_cons,List.sum_cons,List.length_cons]
    constructor
    · exact fun h => h.elim (by omega) ih.1
    · rw [ih.2]; omega

theorem problem_sum (hd : Capped d a b) (hX : FitsBoard d X) (hx : X 0=true) :
    0 ∉ (problem a b).Costs (bits X) ∧
    ((problem a b).Costs (bits X)).sum = outlay d X + (receivers a b).length := by
  have h : (problem a b).Costs (bits X) = (receivers a b).map (fun i => billAt d X i + 1) := by
    change ((receivers a b).map (rowAt a b)).map _ = _
    rw [List.map_map]
    exact List.map_congr_left fun _ hi => row_account hd hX hx hi
  have he : ((receivers a b).map (billAt d X)).sum = outlay d X := by
    apply sum_inside
    intro i hi he
    rw [billAt,if_neg]
    simpa [inside_iff hd hi] using he
  rw [h,←he]
  exact plus_count _ _

theorem cost_goal (hd : Capped d a b) (hX : FitsBoard d X) (hx : X 0=true)
    (hG : (problem a b).Goal (cap a b) (bits X)) :
    (outlay d X:ℤ) + net d X ≤ (budget:ℤ) := by
  obtain ⟨h0,hs⟩ := problem_sum hd hX hx
  specialize hG h0
  rw [hs] at hG
  simp only [cap,problem,gates_read (supported hd hX)] at hG
  rw [cap_net hd,net_base,net_wall,net_wall]
  omega

theorem priced_cap (hd : Capped d a b) (ht : task a b) : Priced d := by
  intro X hX hx
  apply cost_goal hd hX hx
  apply (State.step_goal (i:=0)).mp
  rw [bits_zero,hx]
  exact ht (State.step_well (problem_well a b) 0 true) _

end Broadcast.Board.EdgeCost
