import Broadcast.Bridge

/-! The exact interface between the abstract branch checker and the
discharging bound. Note the one-unit encoding offset on each row. -/

namespace Broadcast.Branch
open Grid

theorem charge_bill (L : List Fee) (X : Config) :
    paid (L.map Fee.bill) X = charge L (bits X) := by
  simp [paid,charge,List.map_map,Function.comp_def,Fee.bill]

theorem transfer_bill (E : List Edge) (X : Config) :
    paid (E.map Edge.bill) X = pay (bits X) (E.map Edge.send) := by
  simp [paid,pay,List.map_map,Function.comp_def,Edge.bill]

theorem reverse_bill {E : List Edge} (h : E.all Edge.aligned = true) (X : Config) :
    got (E.map Edge.bill) X = pay (bits X) (E.map Edge.recv) := by
  unfold got pay
  simp only [List.map_map,Function.comp_def]
  exact congrArg List.sum (List.map_congr_left fun e he => Edge.aligned_read (List.all_eq_true.mp h e he) X)

theorem fee_away (L : List Fee) {X : Config} (hx : X 0 = false) :
    got (L.map Fee.bill) X = 0 := by
  induction L with
  | nil => rfl
  | cons b bs ih =>
    change b.charge (bits (view X (-pos b.dest))) + got (bs.map Fee.bill) X = 0
    simp [Fee.charge,bits,view,hx,ih]

theorem flow_away {E : List Edge} (h : E.all Edge.aligned = true)
    {X : Config} (hx : X 0 = false) : paid (E.map Edge.bill) X = 0 := by
  induction E with
  | nil => rfl
  | cons e es ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    change e.bill.amount X + paid (es.map Edge.bill) X = 0
    rw [Edge.away h.1 hx, ih h.2, Nat.add_zero]

theorem fee_at {L : List Fee} {K r} (ha : L.all Fee.aligned = true)
    (hp : Adequate L r K) {X : Config} (hs : Supplied 3 r near2 X) (hx : X 0 = true) :
    ∀ b ∈ L, b.row.read (bits X) ≠ 0 ∧
       b.bill.amount (view X (-b.bill.dir)) + 1 = b.row.read (bits X) := by
  intro b hb
  let Y := view X (-pos b.dest)
  have hy : bits Y b.dest = true := by simp [bits,Y,view,hx]
  have h : r ≤ sig3 (bits Y) := (local_signal Y) ▸ hs (-pos b.dest)
  have hn := (hp (bits Y) h).2 _ hb hy
  have he := Fee.aligned_read (List.all_eq_true.mp ha b hb) X
  rw [he]
  refine ⟨hn,?_⟩
  change b.charge (bits Y) + 1 = b.raw (bits Y)
  simp only [Fee.charge,hy,cond_true]
  omega

theorem fee_count {L : List Fee} {X : Config}
    (h : ∀ b ∈ L, b.row.read (bits X) ≠ 0 ∧
       b.bill.amount (view X (-b.bill.dir)) + 1 = b.row.read (bits X)) :
    0 ∉ (L.map Fee.row).map (Row.read (bits X)) ∧
    ((L.map Fee.row).map (Row.read (bits X))).sum = got (L.map Fee.bill) X + L.length := by
  induction L with
  | nil => simp [got]
  | cons b L ih =>
    obtain ⟨hn,he⟩ := h b (by simp)
    obtain ⟨h0,hs⟩ := ih fun b' h' => h b' (List.mem_cons_of_mem b h')
    simp only [List.map_cons,List.mem_cons,List.sum_cons,List.length_cons]
    constructor
    · exact fun hh => hh.elim (Ne.symm hn) h0
    · change _ = (b.bill.amount (view X (-b.bill.dir)) + got (L.map Fee.bill) X) + _
      rw [hs,← he]
      omega

theorem dual_load {L : List Fee} {E : List Edge} {K r W : ℕ}
    (ha : L.all Fee.aligned = true) (hb : L.all (fun b => b.row.cost.valid) = true)
    (he : E.all Edge.aligned = true) (hp : Adequate L r K)
    (hc : Full (W + L.length) (state0 L E) 0 0)
    (X : Config) (hs : Supplied 3 r near2 X) :
    got (L.map Fee.bill) X + paid (E.map Edge.bill) X ≤
      (if X 0 then W else 0) + got (E.map Edge.bill) X := by
  cases hx : X 0 with
  | false => simp [fee_away L hx,flow_away he hx]
  | true =>
    have hw : (start L E).Well := by
      intro b h
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
      exact List.all_eq_true.mp hb f hf
    have hG : (start L E).Goal (W + L.length) (bits X) := by
      apply (State.step_goal (i := 0)).mp
      rw [bits_zero,hx]
      exact hc.root (State.step_well hw 0 true) _
    obtain ⟨h0,hv⟩ := fee_count (fee_at ha hp hs hx)
    specialize hG h0
    change ((L.map Fee.row).map (Row.read (bits X))).sum + pay (bits X) (E.map Edge.send)
      ≤ W + L.length + pay (bits X) (E.map Edge.recv) at hG
    rw [hv] at hG
    rw [transfer_bill,reverse_bill he,if_pos rfl]
    omega

theorem certified {L : List Fee} {E : List Edge} {K r W : ℕ}
    (hw : 0 < W) (ha : L.all Fee.aligned = true)
    (hb : L.all (fun b => b.row.cost.valid) = true)
    (he : E.all Edge.aligned = true) (hp : Adequate L r K)
    (hc : Full (W + L.length) (state0 L E) 0 0)
    {T : Set Pt} (hT : Covers 3 r T) : (K:ℝ)/W ≤ delta 3 r := by
  apply price_bound near2_complete (L.map Fee.bill) (E.map Edge.bill) _ (dual_load ha hb he hp hc) hw hT
  intro X h
  rw [local_signal] at h
  rw [charge_bill]
  exact (hp _ h).1

end Broadcast.Branch
