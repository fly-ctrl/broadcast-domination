import Broadcast.Forbidden
/-! One reject witness per canonical candidate, followed by closure
of the smaller output table under the two generators. -/
namespace Broadcast.Packed
open Grid

def Closed (K : Dict) := K.every (fun m =>
  K.atKey (move m m1.wires) 0 == 1 && K.atKey (move m m2.wires) 0 == 1)

theorem Reach.hit {K : Dict} {m n : ℕ} (h : Reach m n) (hc : Closed K=true) (hm : Hit K m) :
    Hit K n := by
  induction h with
  | same => exact hm
  | next _ he hn ih =>
    have hg := ih.enforce hc
    simp only [Bool.and_eq_true,beq_iff_eq] at hg
    rcases he with he|he
    · rw [← he.move_eq first_motion.2.1 hn]; exact hg.1
    · rw [← he.move_eq second_motion.2.1 hn]; exact hg.2

def pairClash (r m k : ℕ) : Bool :=
  let i := k/1024
  let j := k%1024
  m.testBit i && m.testBit j && decide (Blocked r (coord j-coord i))

theorem Spaced.pass {m r : ℕ} (hs : Spaced r m) (k : ℕ) : pairClash r m k ≠ true := by
  intro h
  simp only [pairClash,Bool.and_eq_true,decide_eq_true_eq] at h
  revert h
  exact fun ⟨⟨hx,hy⟩,hb⟩ => hs _ _ hx hy hb

def Pure (r : ℕ) (K : Dict) := K.every (fun m => m &&& forbidden r == 0)
def Cull (r : ℕ) (K W J : Dict) := K.every (fun m =>
  J.atKey m 0 == 1 || pairClash r m (W.atKey m 0))

theorem cull {K W J : Dict} {P : Problem} {r : ℕ} {T : Set Pt}
    (he : ∀ m, P.keep m=true → Hit K m)
    (hp : Pure r K=true) (hb : Cull r K W J=true) (hc : Closed J=true)
    (hu : ∀ p ∈ T, P.Tight (photo big T p)) :
    ∀ p ∈ T, Hit J (photo big T p) := by
  have hm (p : Pt) : photo big T p ≼ₘ big := below_right _ _
  have ha (p : Pt) (hq : p ∈ T) : Clean r (photo big T p) := by
    obtain ⟨n,hn,hr,hk⟩ := hu p hq
    exact (hr.inverse (hm p)).clean (clean_mask hn (beq_iff_eq.mp ((he _ hk).enforce hp)))
  intro p hq
  obtain ⟨n,hn,hr,hk⟩ := hu p hq
  have hh := (he _ hk).enforce hb
  simp only [Bool.or_eq_true,beq_iff_eq] at hh
  exact (hr.inverse (hm p)).hit hc (hh.resolve_right ((hr.spaced (spaced_of_clean ha p)).pass _))

end Broadcast.Packed
