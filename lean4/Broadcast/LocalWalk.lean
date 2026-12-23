import Broadcast.Income
import Broadcast.Bonds

/-! Radius bookkeeping on the integer grid. -/
namespace Broadcast.Grid

theorem supplier {t r : ℕ} {T : Set Pt} (hc : Covers t r T) (hr : 0 < r) (x : Pt) :
    ∃ p ∈ T, dist x p < t := by
  obtain ⟨s,hs,ht⟩ := hc x
  by_contra! h
  have he : ∑ q ∈ s, power t x q = 0 :=
    Finset.sum_eq_zero (fun q hq => Nat.sub_eq_zero_of_le (h q (hs q hq)))
  omega

theorem one_nearer {p x : Pt} (h : 0 < dist p x) :
    ∃ y, dist p x = dist p y + 1 ∧ dist y x = 1 := by
  unfold dist at h
  rcases lt_trichotomy x.1 p.1 with hx|hx|hx
  · exact ⟨(x.1+1,x.2), by simp [dist]; omega, by simp [dist]⟩
  · rcases lt_or_ge x.2 p.2 with hy|hy
    · exact ⟨(x.1,x.2+1), by simp [dist]; omega, by simp [dist]⟩
    · exact ⟨(x.1,x.2-1), by simp [dist]; omega, by simp [dist]⟩
  · exact ⟨(x.1-1,x.2), by simp [dist]; omega, by simp [dist]⟩

theorem by_units (P : Pt → Prop) {o : Pt} {s : ℕ} (h : P o)
    (hh : ∀ x y, dist o x < s → dist x y=1 → P x → P y) :
    ∀ x, dist o x ≤ s → P x := by
  have ha (n : ℕ) : ∀ x, dist o x = n → n ≤ s → P x := by
    induction n with
    | zero =>
      intro x hx _
      rwa [← Shell.zero_iff.mp hx]
    | succ n ih =>
      intro x hx hn
      obtain ⟨y,hy,hd⟩ := one_nearer (p:=o) (x:=x) (by omega)
      exact hh y x (by omega) hd (ih y (by omega) (by omega))
  exact fun x => ha _ x rfl

def Within (T : Set Pt) (o : Pt) (s : ℕ) (P : Pt → Prop) :=
  ∀ p ∈ T, dist o p ≤ s → P p

theorem within_mono {T : Set Pt} {o : Pt} {s d : ℕ} {P : Pt → Prop}
    (h : Within T o s P) (hd : d ≤ s) : Within T o d P :=
  fun p hp hx => h p hp (hx.trans hd)

/-- A matching tower can take up to two steps of length at most 2k,
while staying within k of the next site after both steps. -/
def CanWalk (T : Set Pt) (k : ℕ) (p : Pt) :=
  ∀ x, dist p x ≤ k+1 →
    ∃ z ∈ T, dist p z ≤ 2*k ∧ ∃ q ∈ T, dist z q ≤ 2*k ∧ dist q x ≤ k

theorem walk {T : Set Pt} {o : Pt} {s k : ℕ} {P : Pt → Prop}
    (h : ∃ p ∈ T, dist o p ≤ k ∧ P p)
    (localWalk : ∀ p ∈ T, dist o p ≤ s+k → P p → CanWalk T k p)
    (extendsTo : ∀ p ∈ T, dist o p ≤ s+3*k → P p →
      ∀ q ∈ T, dist p q ≤ 2*k → P q) :
    ∀ x, dist o x ≤ s → ∃ p ∈ T, dist x p ≤ k ∧ P p := by
  refine by_units (o:=o) (s:=s) (fun x => ∃ p ∈ T, dist x p ≤ k ∧ P p) h ?_
  rintro x y hx hxy ⟨p,hp,hxp,hh⟩
  have hp' : dist o p ≤ s+k := (Shell.triangle o p x).trans (by omega)
  have hpy : dist p y ≤ k+1 := (Shell.triangle p y x).trans (by rw [Shell.symm p x]; omega)
  obtain ⟨z,hz,hpz,q,hq,hzq,hqy⟩ := localWalk p hp hp' hh y hpy
  have hz' : dist o z ≤ s+3*k := (Shell.triangle o z p).trans (by omega)
  exact ⟨q,hq,by rwa [Shell.symm],extendsTo z hz hz' (extendsTo p hp (by omega) hh z hz hpz)
    q hq hzq⟩

theorem connected {T : Set Pt} {k : ℕ} (h : ∀ p ∈ T, CanWalk T k p) {P : Pt → Prop}
    (h0 : ∃ p ∈ T, P p)
    (step : ∀ p ∈ T, P p → ∀ q ∈ T, dist p q ≤ 2*k → P q) :
    ∀ p ∈ T, P p := by
  obtain ⟨o,ho,he⟩ := h0
  intro p hp
  obtain ⟨q,hq,hd,hh⟩ := walk (o:=o) (s:=dist o p) (k:=k) (P:=P)
    ⟨o,ho,by simp [dist],he⟩ (fun x hx _ _ => h x hx)
    (fun x hx _ => step x hx) p le_rfl
  exact step q hq hh p hp (by rw [Shell.symm]; omega)

end Broadcast.Grid
