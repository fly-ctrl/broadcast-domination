import Broadcast.Realize
/-! Sections 25 and 31. Continuous boxes of valid single lattices,
including every boundary. -/
noncomputable section
namespace Broadcast.Plane
open Linear
variable {C p h t : ℝ}

theorem box_G (hc : 0 < C) (hp : 9*C/32 ≤ p) (hp' : p ≤ 11*C/32)
    (hh : 0 ≤ h) (hh' : h ≤ C/64) (ht : 13*C/40 ≤ t) (ht' : t ≤ C/3) :
    ∀ x, Served t (4*t-C) (basis p (2*p-C/2-h) (C/2-p-h) (C-2*p)) x := by
  apply sole checkedG (u:=C/960) (R:=C/4) (a:=p) (b:=h) (c:=t) <;> try linarith
  intro x y
  simp [chartG,Patch.pattern,holds_cons,holds_nil,Motif.mk.injEq,Prod.ext_iff]
  all_goals (repeat' apply And.intro) <;> linarith

theorem box_I (hc : 0 < C) (hp : |p-5*C/16| ≤ C/120)
    (hh : 0 ≤ h) (hh' : h ≤ C/192) (ht : 13*C/40 ≤ t) (ht' : t ≤ C/3) :
    ∀ x, Served t (4*t-C) (basis p (2*p-C/2-h) (C/2-p+h) (C-2*p)) x := by
  rw [abs_le] at hp
  apply sole checkedI (u:=C/960) (R:=C/4+h) (a:=p) (b:=h) (c:=t) <;> try linarith
  intro x y
  simp [chartI,Patch.pattern,holds_cons,holds_nil,Motif.mk.injEq,Prod.ext_iff]
  all_goals (repeat' apply And.intro) <;> linarith

end Broadcast.Plane
end
