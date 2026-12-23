import Broadcast.ChainRules
/-! Both free families in the coordinates of §14. The sequence domains
are all of ℤ. A periodicity hypothesis enters only for classification. -/
noncomputable section
namespace Broadcast.Grid

def digit (b : Bool) : ℤ := if b then 1 else 0
def Recurs (h : ℤ → Bool) := ∃ n : ℤ, 0<n ∧ ∀ j : ℤ, h (j+n)=h j

def chain (h : ℤ → Bool) : Set Pt := {p |
  ∃ i : ℤ, p.1-p.2=5*i ∧ p.1%2=digit (h i)}

def Phases (h : ℤ → Bool) (a : ℤ → ℤ) :=
  ∀ j, (a (j+1))%3=(a j+digit (h j)+digit (h (j+1))-1)%3

def pairs (h : ℤ → Bool) (a : ℤ → ℤ) : Set Pt := {p |
  ∃ i : ℤ, (p.1+p.2=3*i-1 ∧ p.1%3=(a i-digit (h i))%3) ∨
    (p.1+p.2=3*i+1 ∧ p.1%3=(a i+digit (h i))%3)}

theorem digit_bounds (b : Bool) : 0 ≤ digit b ∧ digit b ≤ 1 := by cases b <;> decide
theorem digit_exact (v : ℤ) (h : 0 ≤ v) (hv : v < 2) : digit (decide (v=1))=v := by
  unfold digit
  split <;> simp_all
  omega

theorem from_levels {b t : Bool} {k : ℤ} {T U : Set Pt}
    (ha : ∀ p : Pt, strand b p.1 (k+level t p) ∈ T ↔ p ∈ U) : CopyOf T U := by
  let s : Plane.Motion := ⟨false,false,decide (b ≠ t)⟩
  let w := strand b 0 k
  have hh (p : Pt) : w + motion s p = strand b p.1 (k+level t p) := by
    cases b <;> cases t <;> ext <;> simp [motion,intFlip,s,w,strand,level] <;> ring
  refine ⟨w,s,?_⟩
  ext x
  constructor
  · intro hx
    let p := motion s.inv (x-w)
    have he : w+motion s p = x := by rw [show p = _ from rfl,turn_forward,add_sub_cancel]
    refine ⟨p,(ha p).mp ?_,he⟩
    rwa [← hh,he]
  · rintro ⟨p,hp,rfl⟩
    dsimp
    rw [hh]
    exact (ha _).mpr hp

theorem chain_at (h : ℤ → Bool) (i x : ℤ) :
    strand false x (5*i) ∈ chain h ↔ x%2=digit (h i) := by
  constructor
  · rintro ⟨j,hj,hx⟩
    have he : i=j := by simp [strand] at hj;omega
    exact he.symm ▸ hx
  · intro hx
    exact ⟨i,by simp [strand],hx⟩

end Broadcast.Grid

namespace Broadcast.Four4
open Grid Packed

theorem chain_form {T : Set Pt} (h : Minimizer 4 4 T) (hn : ¬CopyOf T model10) :
    ∃ f, CopyOf T (chain f) := by
  obtain ⟨b,ha⟩ := orient h hn
  obtain ⟨p,hp,_⟩ := supplier h.2.1 (by decide) 0
  let k := level b p
  have ht := common h ha p hp
  have hs := (chain_rows ha).1
  have hu (i : ℤ) := hs.choose_row (every_fifth ha (occupied b hp) i)
  choose u hu using hu
  let f := fun i => decide (u i=1)
  have he (i) : digit (f i)=u i := digit_exact _ (hu i).1 (hu i).2.1
  refine ⟨f,from_levels (b:=b) (k:=k) (t:=false) ?_⟩
  intro x
  have hx : level false x = x.1-x.2 := by simp [level,sub_eq_add_neg]
  constructor
  · intro hh
    have hd := ht _ hh
    rw [level_strand] at hd
    change (k+level false x)%5=k%5 at hd
    let i := level false x/5
    have hi : level false x = 5*i := by unfold i;omega
    rw [hi] at hh
    refine ⟨i,hx.symm.trans hi,?_⟩
    rw [he]
    exact ((hu i).2.2 _).mp hh
  · rintro ⟨i,hi,hh⟩
    rw [he] at hh
    rw [hx,hi]
    exact ((hu i).2.2 _).mpr hh

end Broadcast.Four4
end
