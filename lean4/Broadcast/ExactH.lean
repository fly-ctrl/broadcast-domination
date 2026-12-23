import Broadcast.ExactG
import Broadcast.Residues
/-! Theorem H, strict comparison with all single lattices. -/
noncomputable section
namespace Broadcast.Grid
open Index
variable {t r : ℕ}

def Beats (t r : ℕ) : Prop :=
  ∃ p q v, det p q ≠ 0 ∧ Disjoint (coset 0 p q) (coset v p q) ∧
    Covers t r (pair p q v) ∧ density (pair p q v) = 2/(H₃ t r:ℝ) ∧
    density (pair p q v) < deltaLat t r ∧ delta t r < deltaLat t r ∧
    ∀ T, Single T → Covers t r T → density (pair p q v) < density T

theorem exact_H (ht : 3 ≤ t) (hr : 2 ≤ r) (hrt : r ≤ t)
    (hh : max (H₁ t r) (H₂ t r) < H₃ t r) (hn : (t,r) ≠ (6,6)) : Beats t r := by
  have h : Range t r := ⟨ht,hr,hrt⟩
  obtain ⟨p,q,v,hs,_,hc,hd⟩ := Index.two h hh hn
  have hl : density (pair p q v) < deltaLat t r := by
    rw [hd,exact_G ht hr hrt]
    apply div_lt_div_of_pos_left (by norm_num)
    · exact_mod_cast h.positive
    · exact_mod_cast hh
  exact ⟨p,q,v,hs.independent,hs.disjoint,hc,hd,hl,(delta_le hc).trans_lt hl,
    fun _ h' hc' => hl.trans_le (grid_lat_le h' hc')⟩

theorem diagonal_H (ht : 7 ≤ t) (hh : Class (C t t)) : Beats t t :=
  exact_H (by omega) (by omega) le_rfl (diagonal ht hh)
    (by intro he; have := (Prod.mk.inj he).1; omega)

theorem classes_H (f : ℕ) :
    ((Finset.range 32).filter fun a : ℕ => Class (3*(a:ℤ)+f)).card = 23 ∧
    ∀ t : ℕ, 100*(f+1) ≤ t → Class (3*((t%32:ℕ):ℤ)+f) → Beats t (t-f) := by
  refine ⟨count f,?_⟩
  intro t ht hh
  exact exact_H (by omega) (by omega) (by omega)
    (eventual f ht ((residue_of_difference (by omega : f ≤ t)).mpr hh))
    (by intro he; have := (Prod.mk.inj he).1; omega)

end Broadcast.Grid
end
