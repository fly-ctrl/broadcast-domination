import Broadcast.EdgeState
/-! The reduced rows and transfers have the same meaning at any
configuration in which all excluded bits are vacant. -/
namespace Broadcast.Board.EdgeCost
open Grid Branch

def Supported (u X : Bits) := ∀ i, X i=true → u i=true

theorem code_mono (f : ℕ) : Monotone (code f) := by
  intro m n h
  by_cases hm : m=0
  · subst m; simp [code]
  have hn : n ≠ 0 := by omega
  have hm' : (m == 0) = false := by simpa using hm
  have hn' : (n == 0) = false := by simpa using hn
  simp only [code,hm',hn',Bool.cond_false]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

theorem trim_top (u : Bits) (f : ℕ) {t : Tree} (ht : t.valid=true) (ks : List ℕ) :
    (trimTree u f t ks).valid=true ∧ (trimTree u f t ks).top ≤ code f t.top := by
  induction t generalizing ks with
  | leaf => exact ⟨rfl,le_rfl⟩
  | fork n l r il ir =>
    simp only [Tree.valid,Bool.and_eq_true,decide_eq_true_eq] at ht
    cases ks with
    | nil => exact ⟨rfl,Nat.zero_le _⟩
    | cons k ks =>
      have ha := il ht.1.2 ks
      have hb := ir ht.2 ks
      have hl := ha.2.trans (code_mono f ht.1.1.1)
      have hr := hb.2.trans (code_mono f ht.1.1.2)
      rw [trimTree]
      cases u k
      · exact ⟨ha.1,hl⟩
      · refine ⟨?_,le_rfl⟩
        simp [Tree.valid,hl,hr,ha.1,hb.1]

variable {u X : Bits}
theorem trim_read (hs : Supported u X) (f : ℕ) (t : Tree) (ks : List ℕ) :
    (trimTree u f t ks).eval X (ks.filter u) = code f (t.eval X ks) := by
  induction t generalizing ks with
  | leaf => rfl
  | fork n l r il ir =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      rw [trimTree,List.filter_cons,Tree.eval]
      cases hu : u k
      · have hx : X k=false := Bool.eq_false_iff.mpr (fun h => Bool.false_ne_true (hu.symm.trans (hs _ h)))
        simp [hx,il]
      · cases hv : X k <;> simp [Tree.eval,hv,il,ir]

theorem trimGate_read (hs : Supported u X) (f : ℕ) (L : List Gate) :
    pay X (L.filterMap (trimGate u f)) = pay X L*f := by
  induction L with
  | nil => simp [pay]
  | cons g L ih =>
    rw [List.filterMap_cons,trimGate]
    have he : pay X (g::L)=g.read X+pay X L := rfl
    rw [he,add_mul]
    cases hv : g.tests.all (fun z => u z.1 || !z.2)
    · have hh : g.matches X = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        have : g.tests.all (fun z => u z.1 || !z.2)=true := by
          apply List.all_eq_true.mpr
          intro i hi
          have hy := beq_iff_eq.mp (List.all_eq_true.mp ht i hi)
          rw [← hy,Bool.or_eq_true]
          cases hx : X i.1
          · exact .inr rfl
          · exact .inl (hs _ hx)
        simp [hv] at this
      simpa [Gate.read,hh] using ih
    · have hh : (Gate.mk (g.tests.filter (fun z => u z.1)) (g.weight*f)).matches X =
          g.matches X := by
        apply Bool.eq_iff_iff.mpr
        simp only [Gate.matches,List.all_eq_true,List.mem_filter,beq_iff_eq]
        constructor
        · intro ht i hi
          by_cases hu : u i.1 = true
          · exact ht i ⟨hi,hu⟩
          have hx : X i.1=false := Bool.eq_false_iff.mpr (fun h => hu (hs _ h))
          have hy := List.all_eq_true.mp hv i hi
          simp [hu] at hy
          simp [hy,hx]
        · exact fun ht i hi => ht i hi.1
      change (Gate.mk _ (g.weight*f)).read X + pay X (L.filterMap (trimGate u f)) = _
      rw [ih,Gate.read,Gate.read,hh]
      cases g.matches X <;> simp

theorem gates_read (hs : Supported u X) (E L J : List Gate) :
    pay X (gates u E L J) = pay X E*330 + pay X L + pay X J := by
  have h (l j : List Gate) : pay X (l ++ j)=pay X l+pay X j := by simp [pay]
  simp only [gates,h,trimGate_read hs,mul_one]

end Broadcast.Board.EdgeCost
