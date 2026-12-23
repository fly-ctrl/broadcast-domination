import Broadcast.SmallSignals
/-! §19 at t=2. The local five-site rules also give the full
constant-signal classification with no initial periodicity condition. -/
open scoped Classical
noncomputable section
namespace Broadcast.Grid
variable {T : Set Pt} {r : ℕ}

theorem rules_iff (T : Set Pt) (r : ℕ) :
    (∀ p, rawSignal 2 T p=r) ↔ Rule (X T) r := by
  constructor
  · intro h
    exact ⟨fun x y => by unfold X; split <;> decide,
      fun x y => (two_cross T x y).symm.trans (h _)⟩
  · rintro h ⟨x,y⟩
    exact (two_cross T x y).trans (h.signal x y)

theorem two_compl (T : Set Pt) (p : Pt) :
    rawSignal 2 T p + rawSignal 2 Tᶜ p=6 := by
  have he (x y : ℤ) : X T x y + X Tᶜ x y = 1 := by
    by_cases h : (x,y)∈T <;> simp [X,h]
  obtain ⟨x,y⟩ := p
  rw [two_cross,two_cross,cross,cross]
  have := he x y
  have := he (x+1) y
  have := he (x-1) y
  have := he x (y+1)
  have := he x (y-1)
  omega

theorem tiny_two (he : ∀ p, rawSignal 2 T p=r) (hr : r≤1) : r=0 ∧ T=∅ := by
  have ht : T=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ hp
    have h := (rules_iff T r).mp he |>.signal x y
    have hx : X T x y=1 := by simp [X,hp]
    unfold cross at h
    omega
  subst T
  have h := he (0,0)
  rw [two_cross] at h
  simpa [cross,X] using h.symm

theorem raw_two (T : Set Pt) (r : ℕ) :
    (∀ p, rawSignal 2 T p=r) ↔
      (r=0 ∧ T=∅) ∨
      (r=2 ∧ ∃ (s : Fin 3) (b : Bool), X Tᶜ=Rule.diag s.val b) ∨
      (r=3 ∧ ∃ s : Fin 4, X T=Rule.band s.val ∨ X T=flip (Rule.band s.val)) ∨
      (r=4 ∧ ∃ (s : Fin 3) (b : Bool), X T=Rule.diag s.val b) ∨
      (r=6 ∧ T=Set.univ) := by
  rw [←Rule.band_iff,←Rule.diag_iff,←Rule.diag_iff,←rules_iff,←rules_iff,←rules_iff]
  constructor
  · intro h
    have hc (p : Pt) : rawSignal 2 Tᶜ p=6-r := by have := two_compl T p;rw [h] at this;omega
    have hmax := two_compl T 0
    rw [h] at hmax
    rcases show r≤1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ 5≤r by omega with h'|rfl|rfl|rfl|h'
    · exact .inl (tiny_two h h')
    · exact .inr (.inl ⟨rfl,hc⟩)
    · exact .inr (.inr (.inl ⟨rfl,h⟩))
    · exact .inr (.inr (.inr (.inl ⟨rfl,h⟩)))
    · obtain ⟨hz,ht⟩ := tiny_two hc (by omega)
      exact .inr (.inr (.inr (.inr ⟨by omega,by simpa using ht⟩)))
  · rintro (⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,rfl⟩) ⟨x,y⟩
    · rw [two_cross];simp [cross,X]
    · have hc := two_compl T (x,y);rw [h] at hc;omega
    · apply h
    · apply h
    · rw [two_cross];simp [cross,X]

theorem two_periodic (h : ConstantRaw 2 T) : DoublyPeriodic T := by
  obtain ⟨n,hn,hp⟩ := first_period le_rfl h
  refine ⟨(n,0),(0,n),by simp [det,hn.ne'],?_,?_⟩
  · simpa using hp (1,0)
  · simpa using hp (0,1)

end Broadcast.Grid
end
