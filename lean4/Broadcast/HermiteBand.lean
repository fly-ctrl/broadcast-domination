import Broadcast.HermiteValues
/-! Verify two proposed optima together. A standard code must be
bounded by b. Every code, including a standard one, is bounded by a. -/
namespace Broadcast.Grid.Hermite
variable {a b : ℤ} {h k : Code} {t r : ℕ}

def outside (a b : ℤ) (t r : ℕ) : Bool :=
  ((band (mass t r/r)).filter fun h =>
    decide (a < index h ∨ (h.g=1 ∧ b < index h))).all fun h => !(check h t r)

theorem reject (hcheck : outside a b t r=true) (hk : k∈catalogue t r) :
    index k≤a ∧ (k.g=1 → index k≤b) := by
  rw [catalogue,List.mem_toFinset,List.mem_filter] at hk
  rw [outside,List.all_eq_true] at hcheck
  have hn : ¬(a < index k ∨ (k.g=1 ∧ b < index k)) := by
    intro he
    have hp := hcheck k (List.mem_filter.mpr ⟨hk.1,decide_eq_true he⟩)
    simp [hk.2] at hp
  omega

theorem confirm_band (hr : 0<r) (ht : r≤t)
    (hh : Good h) (hp : check h t r=true)
    (hk : Good k) (hq : check k t r=true) (hg : k.g=1)
    (hcheck : outside (index h) (index k) t r=true) :
    deltaLat t r=1/((h.a:ℝ)*h.g) ∧ deltaStandard t r=1/((k.a:ℝ)*k.g) := by
  constructor
  · apply minimum_lattice hr ht
    rw [winners,Finset.mem_filter]
    refine ⟨(in_pool hr ht).mpr ⟨hh,⟨good_single hh,by simp⟩,(check_iff hh).mp hp⟩,?_⟩
    intro x hx
    exact (reject hcheck (Finset.mem_filter.mp hx).1).1
  apply minimum_standard hr ht
  rw [winners,Finset.mem_filter]
  refine ⟨(in_pool hr ht).mpr ⟨hk,⟨good_single hk,fun _ => (standard hk).mpr hg⟩,
    (check_iff hk).mp hq⟩,?_⟩
  intro x hx
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hx
  exact (reject hcheck hm).2 (he rfl)

end Broadcast.Grid.Hermite
