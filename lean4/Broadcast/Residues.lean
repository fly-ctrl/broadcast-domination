import Broadcast.Double
/-! The arithmetic in H. A sufficient onset 100(f+1) for f ≥ 0
is replaced by the paper's exact stated onset on the diagonal. -/
namespace Broadcast.Grid.Index
variable {t r : ℕ}

def Class (c : ℤ) : Prop := c%2=1 ∨ (10 ≤ 3*c%32 ∧ 3*c%32 ≤ 22)
instance (c : ℤ) : Decidable (Class c) := by unfold Class; infer_instance

theorem class_eq (c : ℤ) :
    Class c ↔ c%2=1 ∨ 3*c%32 ∈ ({10,12,14,16,18,20,22} : Finset ℤ) := by
  simp [Class]; omega

theorem win₂ (hc : 20 < C t r) (hh : Class (C t r)) : H₂ t r < H₃ t r := by
  have hh₂ := loss₂ t r
  have hh₃ := loss₃ t r
  have hb : (3*M t r+e t r-8*J t r)^2 ≤ 16 := by
    obtain ⟨ha,hb⟩ := roundJ t r
    nlinarith only [mul_nonneg (by linarith : 0 ≤ 3*M t r+e t r-8*J t r+4)
        (by linarith : 0 ≤ 4-(3*M t r+e t r-8*J t r))]
  rcases even_or_odd t r with he|he
  · have hg : 25 ≤ (3*N t r-16*d t r)^2 := by
      have ha : 3*N t r-16*d t r ≤ -5 ∨ 5 ≤ 3*N t r-16*d t r := by
        unfold Class at hh
        by_cases g : 3*C t r/32 < d t r <;> unfold N M e at * <;> omega
      rcases ha with h|h <;> nlinarith only [h]
    rw [he] at hh₂ hh₃ hb
    linarith only [hh₂,hh₃,hg,hb]
  · rw [he] at hh₂ hh₃ hb
    linarith only [hh₂,hh₃,hb,hc,sq_nonneg (3*N t r-16*d t r)]

theorem eventual₁ {f : ℕ} (ht : 100*(f+1) ≤ t) (hr : r = t-f) : H₁ t r < H₃ t r := by
  have hh₃ := loss₃ t r
  have hb : (3*M t r+e t r-8*J t r)^2 ≤ 16 := by
    obtain ⟨ha,hb⟩ := roundJ t r
    nlinarith only [mul_nonneg (by linarith : 0 ≤ 3*M t r+e t r-8*J t r+4)
        (by linarith : 0 ≤ 4-(3*M t r+e t r-8*J t r))]
  have hl : 9*(C t r)^2-6*C t r-64 ≤ 64*H₃ t r := by
    have hc : 0 ≤ C t r := by unfold C; omega
    rcases even_or_odd t r with he|he <;> rw [he] at hb hh₃ <;> linarith
  have hu := (F_loss (r:=r) (by omega)).2
  have h₁ := mul_nonneg (show (0:ℤ) ≤ (t:ℤ)-100*f-100 by omega)
    (show 0 ≤ (t:ℤ)+58*f+82 by omega)
  have hg : (r:ℤ) = (t:ℤ)-f := by omega
  unfold H₁ D
  unfold C at hl
  rw [hg] at hl hu ⊢
  linarith only [h₁,hl,hu,sq_nonneg (f:ℤ),Int.natCast_nonneg f]

theorem diagonal₁ (ht : 7 ≤ t) (hh : Class (C t t)) : H₁ t t < H₃ t t := by
  have he : D t t = t := by unfold D; omega
  have h : (t:ℝ)^2+(F t:ℝ) < Diagonal.D t := by
    by_cases ho : t%2 = 1
    · exact Diagonal.odd_improvement (by omega) ho
    · unfold Class C at hh; exact Diagonal.even_improvement (by omega) (by omega)
  rw [← diagonal_eq (by omega)] at h
  rw [H₁,he]
  exact_mod_cast h

theorem diagonal (ht : 7 ≤ t) (hh : Class (C t t)) : Strict t t :=
  max_lt (diagonal₁ ht hh) (win₂ (by unfold C; omega) hh)

theorem eventual (f : ℕ) (ht : 100*(f+1) ≤ t) (hh : Class (C t (t-f))) : Strict t (t-f) :=
  max_lt (eventual₁ ht rfl) (win₂ (by unfold C; omega) hh)

theorem class_periodic (x y : ℤ) (h : x%32=y%32) : Class x ↔ Class y := by
  have ha : 3*x%32=3*y%32 := by rw [Int.mul_emod, h, ← Int.mul_emod]
  have hb : x%2=y%2 := by
    rw [← Int.emod_emod_of_dvd x (by decide : (2:ℤ)∣32), h,Int.emod_emod_of_dvd _ (by decide : (2:ℤ)∣32)]
  unfold Class; rw [ha,hb]

set_option maxHeartbeats 2000000 in
theorem class_small : ∀ f : Fin 32,
    ((Finset.range 32).filter fun a : ℕ => Class (3*(a:ℤ)+f)).card = 23 := by decide +kernel

theorem count (f : ℕ) :
    ((Finset.range 32).filter fun a : ℕ => Class (3*(a:ℤ)+f)).card = 23 := by
  have h : ((Finset.range 32).filter fun a : ℕ => Class (3*(a:ℤ)+f)) =
      ((Finset.range 32).filter fun a : ℕ => Class (3*(a:ℤ)+((f%32:ℕ):ℤ))) := by
    ext x; simp only [Finset.mem_filter]; apply and_congr_right; intro _
    apply class_periodic
    rw [Int.add_emod,Int.add_emod (3*(x:ℤ)) ((f%32:ℕ):ℤ)]
    simp
  rw [h]
  exact class_small ⟨f%32,by omega⟩

theorem residue_of_difference {f : ℕ} (hf : f ≤ t) :
    Class (C t (t-f)) ↔ Class (3*((t%32:ℕ):ℤ)+f) := by
  apply class_periodic
  rw [show C t (t-f) = 3*(t:ℤ)+f by unfold C; omega,Int.natCast_emod,Nat.cast_ofNat,Int.add_emod,Int.add_emod (3*((t:ℤ)%32)),Int.mul_emod,Int.mul_emod 3 ((t:ℤ)%32)]
  simp

end Broadcast.Grid.Index
