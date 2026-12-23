import Broadcast.Scores
/-! A finite period check in the modulus, valid for unbounded t. -/
namespace Broadcast.Grid.Index
variable {t r u : ℕ} {k : ℤ}

def raw (t r : ℕ) := (D t r-half r-2*X t r)^2
def debt (t r : ℕ) := if six t r then 12 else raw t r

theorem S₁_eq (t r) : S₁ t r = ideal t r-debt t r := by
  unfold S₁ firstScore debt raw
  split
  next h =>
    obtain ⟨rfl,_⟩ := h
    rw [ideal,show half 12 = 6 by decide]
    ring
  · rfl

theorem raw_eq (he : (t:ℤ) = u+k*half r) : raw t r = raw u r := by
  have h₁ := (near_x t r).sq ((gcd_slip (X u r) (half r) k).mpr (near_x u r).1)
  have h₂ := (near_x u r).sq ((gcd_slip (X t r) (half r) (-k)).mpr (near_x t r).1)
  have hh : D t r = D u r+2*(k*half r) := by unfold D; rw [he]; ring
  unfold raw
  rw [hh] at h₁ ⊢
  linarith only [h₁,h₂]

theorem six_eq (he : (t:ℤ) = u+k*half r) : six t r ↔ six u r := by
  by_cases hr : r=12
  · subst r
    rw [show half 12=6 by decide] at he
    unfold six; omega
  · simp [six,hr]

def Tiny (t r : ℕ) := debt t r ≤ raw t r ∧ debt t r+(F (r-2):ℤ) ≤ (half r)^2 ∧
  (debt t r ≤ 16 ∨ (half r=30 ∧ debt t r ≤ 36))

instance (t r : ℕ) : Decidable (Tiny t r) := by unfold Tiny; infer_instance

theorem tiny_shift (he : (t:ℤ) = u+k*half r) : Tiny t r ↔ Tiny u r := by
  have hd : debt t r = debt u r := by
    simp only [debt,raw_eq he,six_eq he]
  rw [Tiny,Tiny,hd,raw_eq he]

set_option maxHeartbeats 24000000 in
theorem tiny_table : ∀ u : Fin 38, ∀ r : Fin 76, 2 ≤ r.val → u.val < r.val/2 →
    Tiny u.val r.val := by decide +kernel

theorem tiny (hr : 2 ≤ r) (hh : half r < 38) (t : ℕ) : Tiny t r := by
  unfold half at hh
  have he : (t:ℤ) = (t%(r/2):ℕ)+(t/(r/2):ℕ)*half r := by
    have hf : t=t%(r/2)+t/(r/2)*(r/2) := by rw [mul_comm, Nat.mod_add_div]
    rw [half,show (r:ℤ)/2=(r/2:ℕ) by omega]
    exact_mod_cast hf
  have hm := Nat.mod_lt t (show 0 < r/2 by omega)
  exact (tiny_shift he).mpr (tiny_table ⟨_,by omega⟩ ⟨_,by omega⟩ hr hm)

end Broadcast.Grid.Index
