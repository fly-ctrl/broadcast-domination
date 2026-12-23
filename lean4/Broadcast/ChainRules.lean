import Broadcast.LayerSteps
/-! The chain stars force every second point along their direction
and at least one seed on each of the neighboring lines. -/
namespace Broadcast.Four4
open Grid Packed

def rowRule (b : Bool) (m : ℕ) :=
  readsAs big m (strand b 2 0) true && readsAs big m (strand b (-2) 0) true &&
  readsAs big m (strand b 1 0) false &&
  levelHit big m b 5 [0,1,2,3,4,5] && levelHit big m b (-5) [0,-1,-2,-3,-4,-5]

theorem along (b : Bool) : (chains b).all (rowRule b)=true := by cases b <;> decide +kernel

theorem across (b : Bool) : Respects (chains b) laws
    (fun _ d _ => decide (level b d%5=0))=true := by cases b <;> decide +kernel

variable {T : Set Pt} {b : Bool}

theorem chain_rows (ha : ∀ p ∈ T, photo big T p ∈ chains b) :
    Spacing b T 2 ∧ ∀ l, Occupied b T l → Occupied b T (l+5) ∧ Occupied b T (l-5) := by
  have hh (p) (hp : p ∈ T) := List.all_eq_true.mp (along b) _ (ha p hp)
  simp only [rowRule,Bool.and_eq_true] at hh
  have hm := big_ball.bounded
  refine ⟨⟨by decide,?_,?_⟩,?_⟩
  · intro p hp
    exact ⟨(read_entry hm (hh p hp).1.1.1.1).mpr rfl,(read_entry hm (hh p hp).1.1.1.2).mpr rfl⟩
  · intro p hp i hi hj he
    have : i=1 := by omega
    subst i
    cases (read_entry hm (hh p hp).1.1.2).mp he
  · rintro l ⟨x,hx⟩
    have h := hh _ hx
    simpa only [level_strand,sub_eq_add_neg] using
      And.intro (on_level hm h.1.2) (on_level hm h.2)

theorem common (h : Minimizer 4 4 T) (ha : ∀ p ∈ T, photo big T p ∈ chains b)
    (o : Pt) (ho : o ∈ T) : ∀ p ∈ T, level b p%5=level b o%5 := by
  have ht := local_rules h
  refine connected (P:=fun p => level b p%5=level b o%5)
    (fun p hp => walkable hp (ht _ hp)) ⟨o,ho,rfl⟩ ?_
  intro p hp he q hq hd
  have hh := of_decide_eq_true (respects big_ball (across b) (ha p hp) (ht _ hp).2 hq hd)
  rw [level_sub] at hh
  omega

theorem every_fifth (ha : ∀ p ∈ T, photo big T p ∈ chains b)
    {k : ℤ} (hk : Occupied b T k) (i : ℤ) : Occupied b T (k+5*i) := by
  have hh := (chain_rows ha).2
  induction i using Int.induction_on with
  | zero => simpa
  | succ j ih => simpa [mul_add,add_assoc] using (hh _ ih).1
  | pred j ih => simpa [mul_add,sub_eq_add_neg,add_assoc] using (hh _ ih).2

end Broadcast.Four4
