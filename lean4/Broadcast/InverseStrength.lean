import Broadcast.Restore
/-! Section 16. Inverse strength for any nonempty pattern specified
by its period-cell count and two finite blocks of receiver signals.
No access to the pattern beyond the given samples is required. -/
open Finset
namespace Broadcast.Grid.Inverse
variable {T : Set Pt} {n a t r : ℕ} {data : Pt → ℕ → ℕ}

def squareTest (n a r : ℕ) (data : Pt → ℕ → ℕ) (t : ℕ) : Bool :=
  (List.range (2*n)).all fun x => (List.range (2*n)).all fun y =>
    decide (r ≤ recover n a (4*n^2) (data ((x:ℤ)-n,(y:ℤ)-n)) t)
def strength (n a r : ℕ) (data : Pt → ℕ → ℕ) :=
  Threshold.minimize (squareTest n a r data) (r+2*n)

structure Blocks (T : Set Pt) (n a : ℕ) (data : Pt → ℕ → ℕ) : Prop where
  positive : 0<n
  periodic : AxisPeriods n T
  total : (sites T n).card=a
  reads : ∀ p∈box n, ∀ u, u<2*n → data p u=rawSignal u T p

namespace Blocks
variable (h : Blocks T n a data)
include h

theorem retrieves (t : ℕ) {p : Pt} (hp : p∈box n) :
    recover n a (4*n^2) (data p) t=rawSignal t T p := by
  have hn := h.positive
  refine recover_eq hn h.periodic (by positivity) ?_ (h.reads p hp) _
  rw [density_period hn h.periodic.repeats,h.total,box_card];field_simp

theorem exact_test (r t : ℕ) : squareTest n a r data t=true ↔ Covers t r T := by
  rw [h.periodic.test_cell h.positive]
  simp only [squareTest,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro hx p hp
    have hh := mem_box.mp hp
    have he := hx (p.1+n).toNat (by omega) (p.2+n).toNat (by omega)
    rw [show ((↑(p.1+n).toNat-(n:ℤ),↑(p.2+n).toNat-(n:ℤ)):Pt)=p from
      Prod.ext (by dsimp;omega) (by dsimp;omega),h.retrieves t hp] at he
    exact he
  · intro hh x hx y hy
    have hm : ((x:ℤ)-n,(y:ℤ)-n)∈box n := by rw [mem_box];dsimp;omega
    rw [h.retrieves t hm];exact hh _ hm

theorem minimum (he : T.Nonempty) (r t : ℕ) :
    strength n a r data ≤ t ↔ Covers t r T := by
  have hm : Threshold.Increasing (squareTest n a r data) :=
    fun {_ _} hi hj => (h.exact_test _ _).mpr (((h.exact_test _ _).mp hj).strength hi)
  have hb := (h.exact_test r _).mpr (h.periodic.high h.positive he r)
  rw [strength,Threshold.least hm hb,exact_test h]

theorem minimal (he : T.Nonempty) (r : ℕ) :
    IsLeast {t | Covers t r T} (strength n a r data) :=
  ⟨(h.minimum he r _).mp le_rfl,fun t ht => (h.minimum he r t).mpr ht⟩

end Blocks
end Broadcast.Grid.Inverse
