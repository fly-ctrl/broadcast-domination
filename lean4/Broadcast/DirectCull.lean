import Broadcast.Culling
/-! Traverse the canonical tree and an aligned tree of witness pairs
together. Only hits in the canonical tree lead to obligations. -/
namespace Broadcast.Packed
open Grid

def alignedCull (r : ℕ) (J : Dict) : Dict → Dict → Bool
  | .empty, _ => true
  | .step _ _ _ _, .empty => false
  | .step k _ a b, .step i j c d =>
    ((k.testBit i && k.testBit j && decide (Blocked r (coord j-coord i))) ||
       J.atKey k 0 == 1) && alignedCull r J a c && alignedCull r J b d

theorem alignedCull.hit {K W J : Dict} {m r : ℕ} (h : Hit K m)
    (hh : alignedCull r J K W=true) (hs : Spaced r m) : Hit J m := by
  induction K generalizing W with
  | empty => cases h
  | step k v a b ia ib =>
    cases W with
    | empty => cases hh
    | step i j c d =>
      simp only [alignedCull,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
      rw [Hit,Dict.atKey] at h
      by_cases he : m=k
      · subst m
        exact hh.1.1.resolve_left (fun ⟨⟨hi,hj⟩,hb⟩ => hs i j hi hj hb)
      simp only [beq_eq_false_iff_ne.mpr he,cond_false] at h
      split at h
      · exact ia h hh.1.2
      · exact ib h hh.2

theorem aligned_cull {K W J : Dict} {P : Problem} {r : ℕ} {T : Set Pt}
    (he : ∀ m, P.keep m=true → Hit K m)
    (hp : Pure r K=true) (hb : alignedCull r J K W=true) (hc : Closed J=true)
    (hu : ∀ p ∈ T, P.Tight (photo big T p)) :
    ∀ p ∈ T, Hit J (photo big T p) := by
  have hm (p : Pt) : photo big T p ≼ₘ big := below_right _ _
  have ha (p : Pt) (hq : p ∈ T) : Clean r (photo big T p) := by
    obtain ⟨n,hn,hr,hk⟩ := hu p hq
    exact (hr.inverse (hm p)).clean (clean_mask hn (beq_iff_eq.mp ((he _ hk).enforce hp)))
  intro p hq
  obtain ⟨n,hn,hr,hk⟩ := hu p hq
  exact (hr.inverse (hm p)).hit hc (alignedCull.hit (he _ hk) hb (hr.spaced (spaced_of_clean ha p)))

end Broadcast.Packed
