import Broadcast.Scores
/-! A strict improvement on the proposed standard denominator cannot
be realized on the tall branch of the projection inequalities. -/
namespace Broadcast.Grid.Index
variable {t r : ℕ} {p q z w m : ℤ}

theorem gate_I (hm : target t r < m) : Gate t r m := by
  obtain ⟨_,h₂,h₃⟩ := targets t r
  rcases even_or_odd t r with he|he
  · have ha := even_loss he
    have he' : C t r=2*M t r := by rw [recombine,he,add_zero]
    right
    refine ⟨he,?_⟩
    rw [he']
    linarith only [ha,hm,h₃]
  · rw [S₂,if_pos he] at h₂
    exact .inl (h₂.trans hm.le)

theorem Case.tall_I (h : Case t r p q z w) (he : Eligible p q z w) (ht : 22 ≤ t)
    (hs : Project t r p q z w) (hw : D t r < w) : H p q z w ≤ target t r := by
  by_contra! hm
  obtain ⟨_,h₂,h₃⟩ := targets t r
  rcases even_or_odd t r with ho|ho
  · have hn : N t r=M t r := by rw [N,ho]; ring
    have ha := even_loss ho
    have hh := h.toRange.nlarge ht
    have hl : loss t r (H p q z w) < 4*(N t r-1) := by
      rw [loss,ho,hn]
      linarith only [hh,hn,ha,h₃,show target t r+1 ≤ H p q z w by omega]
    obtain ⟨j,hj|hj⟩ := h.offset hs hw ht hl
    · exact hm.not_ge ((hj.standard_bound he).trans h₂)
    · rw [loss,ho,hn] at hj
      linarith only [hj,hm,third_loss ho j,(third_best (t:=t) (r:=r) j).trans h₃]
  · have hb : H₂ t r ≤ H p q z w := by rw [S₂,if_pos ho] at h₂; omega
    obtain ⟨j,hj⟩ := h.long_second hs hw ht (h.toRange.exact_loss ht hb)
    exact hm.not_ge ((hj.standard_bound he).trans h₂)

theorem Extra.below (h : Extra t r p q z w) : H p q z w ≤ target t r := by
  obtain ⟨rfl,h⟩ := h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl|rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> decide +kernel

end Broadcast.Grid.Index
