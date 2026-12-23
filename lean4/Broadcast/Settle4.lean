import Broadcast.Transfer4
import Broadcast.Orbit

/-! Global discharge at strength four. A tower has 44 units of
raw capacity, each split into 240 small units. The fee is subtracted
from the incoming cost and a transfer makes the final adjustment. -/
namespace Broadcast.Packed
open Grid

def Scale.bill (a : Scale) (d : Row) : Bill := ⟨offset d.id,fun X => a.residual (lens X) d⟩

theorem pay_residual {P : Problem} (hv : P.Valid) (X : Config) (hs : P.a.r ≤ localSig 4 vicinity X) :
    240*P.a.r ≤ paid (P.rows.map P.a.bill) X := by
  rw [geometric_signal] at hs
  simp only [paid,List.map_map,Function.comp_def,Scale.bill]
  exact Scale.enough hv.1 hv.2.1 hv.2.2 (lens_sub X) hs

theorem at_tower {P : Problem} (hv : P.Valid) {d : Row} (hd : d ∈ P.rows) (X : Config) :
    (lens (view X (-offset d.id))).testBit d.id = X 0 := by
  have hm : d.id ∈ localIDs := hv.2.2.1 ▸ List.mem_map_of_mem hd
  rw [lens_bit _ hm,view,neg_add_cancel]

theorem got_empty {P : Problem} (hv : P.Valid) {X : Config} (hx : X 0 = false) :
    got (P.rows.map P.a.bill) X = 0 := by
  simp only [got,List.map_map,Function.comp_def,Scale.bill]
  apply List.sum_eq_zero
  intro x hx'
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx'
  rw [Scale.residual,at_tower hv hd,hx,if_neg (by decide)]

theorem row_sum {P : Problem} (hv : P.Valid) {X : Config} (hx : X 0 = true)
    {d : Row} (hd : d ∈ P.rows) :
    (P.a.bill d).amount (view X (-(P.a.bill d).dir)) +
      P.a.fee d (extract (cluster X) d.pos) (sig (extract (cluster X) d.pos)) = 240*d.amt := by
  rw [windows hv.2.2 hd]
  have he := (at_tower hv hd X).trans hx
  rw [Scale.bill]
  simp only [Scale.residual,he,if_true]
  exact Nat.sub_add_cancel (Scale.price_cap hv.1 hv.2.1 hd (lens_sub _) he)

theorem settle {P : Problem} (hv : P.Valid) {X : Config} (hx : X 0 = true)
    (R : List Row) (hr : ∀ d ∈ R, d ∈ P.rows) :
    got (R.map P.a.bill) X + P.a.income (cluster X) R = 240*(R.map Row.amt).sum := by
  induction R with
  | nil => simp [got,Scale.income]
  | cons d R ih =>
    specialize ih fun x hh => hr x (List.mem_cons_of_mem d hh)
    have he := row_sum hv hx (hr d (List.mem_cons_self ..))
    simp only [List.map_cons,List.sum_cons,mul_add,Scale.income,got] at ih ⊢
    rw [add_add_add_comm,he,ih]

def Scale.budget (P : Problem) := 240*44-P.target

theorem load {P : Problem} (hv : P.Valid) {E : List Swap} (ha : E.all Swap.aligned = true)
    (hu : P.Universal (E.map Swap.send) (E.map Swap.recv)) (X : Config)
    (hs : Supplied 4 P.a.r vicinity X) :
    got (P.rows.map P.a.bill) X + paid (E.map Swap.bill) X ≤
      (if X 0 then Scale.budget P else 0) + got (E.map Swap.bill) X ∧
    (X 0 = true → got (P.rows.map P.a.bill) X + paid (E.map Swap.bill) X =
      Scale.budget P + got (E.map Swap.bill) X → P.target ≤ 240*44 → P.Tight (cluster X)) := by
  cases hx : X 0 with
  | false => simp [got_empty hv hx,cash_away ha hx]
  | true =>
    obtain ⟨hl,he⟩ := hu _ (cluster_sub X) (supplied hv hs hx)
    have hh := settle hv hx P.rows (by simp)
    rw [amounts hv.2.2] at hh
    rw [cash_paid,cash_got ha,if_pos rfl,Scale.budget]
    refine ⟨by omega,fun _ h ht => he ?_⟩
    omega

theorem lower {P : Problem} (hv : P.Valid) {E : List Swap} (ha : E.all Swap.aligned = true)
    (hu : P.Universal (E.map Swap.send) (E.map Swap.recv))
    (hb : 0 < Scale.budget P) :
    ((240*P.a.r:ℕ):ℝ) / Scale.budget P ≤ delta 4 P.a.r :=
  price_bound vicinity_complete _ _ (pay_residual hv)
    (fun X hs => (load hv ha hu X hs).1) hb (feasible hv.1.2.1)

end Broadcast.Packed
