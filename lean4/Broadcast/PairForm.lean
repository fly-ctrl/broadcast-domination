import Broadcast.Alternating
/-! Recover the bits and the phases from an axial minimizer.
Line coordinates are chosen only after their exact spacing is proved. -/
namespace Broadcast.D34
open Grid

theorem pairs_form {T : Set Pt} (h : Minimizer 3 4 T) (hn : ¬CopyOf T model6) :
    ∃ f a, Phases f a ∧ CopyOf T (pairs f a) := by
  obtain ⟨b,ha⟩ := orient h hn
  obtain ⟨k,hk⟩ := levels h ha
  obtain ⟨p,hp,_⟩ := supplier h.2.1 (by decide) 0
  have hs := spacing h ha
  have he (i) : ∃ x, strand b x (lowLevel k i) ∈ T := hk.complete ⟨_,hp⟩ i
  choose x hx using he
  have hh (i) := (hk.lower i (x i) (hx i)).1
  choose f hf using hh
  let a := fun i => x i + digit (f i)
  have lo (i y : ℤ) : strand b y (lowLevel k i) ∈ T ↔ y%3=(a i-digit (f i))%3 := by
    simpa [a] using hs.row (hx i) y
  have hi (i y : ℤ) : strand b y (highLevel k i) ∈ T ↔ y%3=(a i+digit (f i))%3 := by
    rw [hs.row (hf i)]
    unfold a;omega
  refine ⟨f,a,?_,from_levels (b:=b) (k:=k) (t:=true) ?_⟩
  · intro i
    have ht := (lo (i+1) _).mp (hk.upper i _ (hf i)).1
    unfold a at *
    omega
  · intro q
    constructor
    · intro hq
      obtain ⟨i,hu⟩ := hk.only _ hq
      rw [level_strand] at hu
      have : level true q=q.1+q.2 := rfl
      refine ⟨i,?_⟩
      rcases hu with hu|hu
      · rw [hu] at hq
        exact Or.inl ⟨by unfold lowLevel at hu;omega,(lo _ _).mp hq⟩
      · rw [hu] at hq
        exact Or.inr ⟨by unfold highLevel at hu;omega,(hi _ _).mp hq⟩
    · rintro ⟨i,⟨hu,hx⟩|⟨hu,hx⟩⟩
      · rw [show k+level true q=lowLevel k i by change k+(q.1+q.2)=_;unfold lowLevel;omega]
        exact (lo _ _).mpr hx
      · rw [show k+level true q=highLevel k i by change k+(q.1+q.2)=_;unfold highLevel;omega]
        exact (hi _ _).mpr hx

end Broadcast.D34
