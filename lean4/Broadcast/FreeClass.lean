import Broadcast.Transverse
/-! Classification including the converse for the two free families. -/
namespace Broadcast.Grid

theorem chain_periodic (h : ℤ → Bool) : DoublyPeriodic (chain h) ↔ Recurs h := by
  constructor
  · intro ht
    obtain ⟨m,hm,hv⟩ := vertical ht
    obtain ⟨n,hn,hh⟩ := (chain_shift _ _).mp hv.neg
    simp only [Prod.fst_neg,Prod.snd_neg,neg_zero,add_zero] at hn hh
    refine ⟨n,by omega,?_⟩
    intro i
    have := digit_bounds (h i)
    exact digit_unique ((hh i).trans (Int.emod_eq_of_lt (by omega) (by omega)))
  · rintro ⟨n,hn,hh⟩
    refine ⟨(2,2),(0,-5*n),by simp [det,hn.ne'],(chain_shift _ _).mpr ⟨0,rfl,?_⟩,
      (chain_shift _ _).mpr ⟨n,by simp,?_⟩⟩
    · intro i
      have := digit_bounds (h i)
      simp only [add_zero];omega
    · intro i
      rw [hh]
      have := digit_bounds (h i)
      simp only [add_zero];omega

theorem pairs_periodic {h : ℤ → Bool} {a : ℤ → ℤ} (ha : Phases h a) :
    DoublyPeriodic (pairs h a) ↔ Recurs h := by
  constructor
  · intro ht
    obtain ⟨m,hm,hv⟩ := vertical ht
    obtain ⟨n,hn,hh⟩ := (pairs_shift _ _ _).mp hv
    simp only [zero_add] at hn
    exact ⟨n,by omega,fun i => (hh i).1⟩
  · rintro ⟨n,hn,hh⟩
    refine ⟨(3,-3),(0,9*n),by simp [det,hn.ne'],(pairs_shift _ _ _).mpr ⟨0,by decide,?_⟩,
      (pairs_shift _ _ _).mpr ⟨3*n,by simp;ring,?_⟩⟩
    · intro i; simp
    · intro i; simpa only [add_zero] using ha.return_three hh i

theorem CopyOf.periodic_iff {T U : Set Pt} (h : CopyOf T U) :
    DoublyPeriodic T ↔ DoublyPeriodic U := by
  obtain ⟨w,s,rfl⟩ := h
  exact periodic_move w s

theorem classify44 (T : Set Pt) :
    Minimizer 4 4 T ↔ CopyOf T model10 ∨ ∃ h, Recurs h ∧ CopyOf T (chain h) := by
  constructor
  · intro ht
    by_cases hf : CopyOf T model10
    · exact Or.inl hf
    obtain ⟨h,he⟩ := Four4.chain_form ht hf
    exact Or.inr ⟨h,(chain_periodic h).mp (he.periodic_iff.mp ht.1),he⟩
  · rintro (hf|⟨h,hp,he⟩)
    · exact hf.optimal best10
    · exact he.optimal ⟨(chain_periodic h).mpr hp,chain_cover h,(chain_density h).trans exact44.symm⟩

theorem classify34 (T : Set Pt) :
    Minimizer 3 4 T ↔ CopyOf T model6 ∨
      ∃ h a, Recurs h ∧ Phases h a ∧ CopyOf T (pairs h a) := by
  constructor
  · intro ht
    by_cases hf : CopyOf T model6
    · exact Or.inl hf
    obtain ⟨h,a,ha,he⟩ := D34.pairs_form ht hf
    exact Or.inr ⟨h,a,(pairs_periodic ha).mp (he.periodic_iff.mp ht.1),ha,he⟩
  · rintro (hf|⟨h,a,hp,ha,he⟩)
    · exact hf.optimal best6
    · exact he.optimal ⟨(pairs_periodic ha).mpr hp,pairs_cover ha,
        (pairs_density h a).trans exact34.symm⟩

end Broadcast.Grid
