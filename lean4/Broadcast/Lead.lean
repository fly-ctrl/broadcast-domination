import Broadcast.ResiduesI
/-! Dominance of the second lattice branch and strict loss from
a nonprimitive nearest projection when the two-coset test is silent. -/
namespace Broadcast.Grid.Index
variable {t r : ℕ}

theorem lower₂ (t r : ℕ) :
    9*(C t r)^2 - 10*C t r*e t r + 17*e t r - 256 ≤ 64*H₂ t r := by
  have h : (3*N t r-16*d t r)^2 ≤ 8^2 := by
    rw [sq_le_sq,abs_of_nonneg (by decide : (0:ℤ)≤8),abs_le]; have := rounding t r; omega
  rw [loss₂]; linarith only [h]

theorem leads {f : ℕ} (ht : 100*(f+1) ≤ t) (hr : r=t-f) : H₁ t r < H₂ t r := by
  have hl : 9*(C t r)^2 - 10*C t r - 256 ≤ 64*H₂ t r := by
    have hc : 0 ≤ C t r := by unfold C; omega
    have hh := lower₂ t r
    rcases even_or_odd t r with he|he <;> rw [he] at hh <;> linarith
  have hu := (F_loss (r:=r) (by omega)).2
  have h₁ := mul_nonneg (show (0:ℤ) ≤ (t:ℤ)-100*f-100 by omega)
    (show 0 ≤ (t:ℤ)+58*f+70 by omega)
  have hg : (r:ℤ) = (t:ℤ)-f := by omega
  unfold H₁ D
  unfold C at hl
  rw [hg] at hl hu ⊢
  linarith only [h₁,hl,hu,sq_nonneg (f:ℤ),Int.natCast_nonneg f]

theorem leads_diagonal (ht : 17 ≤ t) : H₁ t t < H₂ t t := by
  have hf : 4*(F t:ℤ) ≤ ((t:ℤ)-e t t)^2 := by
    have h : F t ≤ (t/2)^2 := by unfold F; dsimp; split <;> omega
    rw [show (t:ℤ)-e t t = 2*((t/2:ℕ):ℤ) by have := parity t t; omega,mul_pow]
    exact_mod_cast Nat.mul_le_mul_left 4 h
  have hh := lower₂ t t
  rw [show C t t=3*t by unfold C; omega] at hh
  rw [H₁,show D t t=t by unfold D; omega]
  have hx : (17:ℤ) ≤ t := by omega
  rcases even_or_odd t t with he|he <;> rw [he] at hf hh <;> nlinarith only [hx,hf,hh]

theorem misses (h : Range t r) (hl : H₁ t r < H₂ t r) (ht : 17 ≤ t)
    (hc : ¬Class (C t r)) (hn : ¬Survives (C t r)) :
    target t r < H₂ t r := by
  have hm : 16 < M t r := by have := h.cmin; unfold M; omega
  have hd : Int.gcd (d t r) (M t r) ≠ 1 := fun he => hn ((survives_iff hm).mpr ⟨hc,he⟩)
  obtain ⟨he,ha,hb⟩ := class_small_residual hc
  rw [target,if_neg (by omega),max_lt_iff,max_lt_iff]
  obtain ⟨q,z,hf,_,hs⟩ := first_exists h
  refine ⟨by rw [← hs]; exact hf.opt.trans_lt hl,?_,?_⟩
  · rw [← S₂_score]
    obtain ⟨hg,hj⟩ := best_score t r (round₂ t r)
    refine lt_of_le_of_ne hg (fun heq => hd ?_)
    have hh := hj.mp heq
    rw [Near,N,he] at hh
    rw [show d t r=round₂ t r by omega,round₂,if_neg (by omega)]
    exact (near_j t r).1
  · have ha' : (3*M t r-16*d t r)^2 ≤ 16 := by
      rw [← show (4:ℤ)^2=16 by decide,sq_le_sq,abs_of_nonneg (by decide : (0:ℤ)≤4),abs_le]
      exact ⟨ha,hb⟩
    have hu := score_loss t r (d t r)
    change 16*H₂ t r = _ at hu
    rw [N,he] at hu
    unfold S₃
    linarith only [hu,hm,ha',third_loss he (Iₛ t r),sq_nonneg (3*M t r+5-16*Iₛ t r)]

end Broadcast.Grid.Index
