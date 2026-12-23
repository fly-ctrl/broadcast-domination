import Broadcast.PhaseShift
/-! All translation periods in the two free families. -/
namespace Broadcast.Grid
variable {T : Set Pt} {h : ℤ → Bool} {a : ℤ → ℤ} {v : Pt}

theorem digit_unique {p q : Bool} (h : digit p=digit q) : p=q := by
  cases p <;> cases q <;> simp_all [digit]

theorem chain_shift (h : ℤ → Bool) (v : Pt) :
    IsPeriod (chain h) v ↔ ∃ n : ℤ, v.1-v.2=5*n ∧
      ∀ i, digit (h (i+n)) = (digit (h i)+v.1)%2 := by
  constructor
  · intro hv
    have ha (i : ℤ) : ∃ j, 5*i + (v.1-v.2)=5*j ∧ (digit (h i)+v.1)%2=digit (h j) := by
      have hd := digit_bounds (h i)
      have hw : strand false (digit (h i)) (5*i) ∈ chain h :=
        (chain_at _ _ _).mpr (Int.emod_eq_of_lt (by omega) (by omega))
      obtain ⟨j,hj,hx⟩ := (hv _).mpr hw
      simp only [Prod.fst_add,Prod.snd_add,strand,Bool.false_eq_true,if_false] at hj
      exact ⟨j,by omega,hx⟩
    obtain ⟨n,hn,_⟩ := ha 0
    refine ⟨n,by omega,?_⟩
    intro i
    obtain ⟨j,hj,hx⟩ := ha i
    rwa [show i+n=j by omega,eq_comm]
  · rintro ⟨n,hn,hh⟩ p
    constructor
    · rintro ⟨j,hj,hx⟩
      have ha := hh (j-n)
      rw [sub_add_cancel] at ha
      have := digit_bounds (h (j-n))
      simp only [Prod.fst_add,Prod.snd_add] at hj hx
      exact ⟨j-n,by omega,by omega⟩
    · rintro ⟨i,hi,hx⟩
      exact ⟨i+n,by simp;omega,by rw [hh,Prod.fst_add];omega⟩

theorem both_digits {e f : Bool} {x y z : ℤ}
    (h₁ : (x-digit e+z)%3=(y-digit f)%3)
    (h₂ : (x+digit e+z)%3=(y+digit f)%3) :
    f=e ∧ y%3=(x+z)%3 := by
  have := digit_bounds e
  have := digit_bounds f
  constructor
  · apply digit_unique
    omega
  · omega

theorem pairs_shift (h : ℤ → Bool) (a : ℤ → ℤ) (v : Pt) :
    IsPeriod (pairs h a) v ↔ ∃ n : ℤ, v.1+v.2=3*n ∧
      ∀ i, h (i+n)=h i ∧ a (i+n)%3=(a i+v.1)%3 := by
  constructor
  · intro hv
    have he (p : Pt) (hp : p ∈ pairs h a) : (p.1+p.2+v.1+v.2)%3 ≠ 0 := by
      obtain ⟨j,⟨hj,_⟩|⟨hj,_⟩⟩ := (hv _).mpr hp <;> simp only [Prod.fst_add,Prod.snd_add] at hj <;> omega
    let lo := fun i => strand true (a i-digit (h i)) (3*i-1)
    let hi := fun i => strand true (a i+digit (h i)) (3*i+1)
    have h₁ (i) : lo i ∈ pairs h a := (pair_lower _ _ _ _).mpr rfl
    have h₂ (i) : hi i ∈ pairs h a := (pair_upper _ _ _ _).mpr rfl
    have hs : v.1+v.2=3*((v.1+v.2)/3) := by
      have hy := he _ (h₁ 0)
      have hz := he _ (h₂ 0)
      simp [lo,hi,strand] at hy hz
      omega
    let n := (v.1+v.2)/3
    refine ⟨n,hs,?_⟩
    intro i
    have hy := (hv _).mpr (h₁ i)
    have hz := (hv _).mpr (h₂ i)
    have hl : lo i + v = strand true (a i-digit (h i)+v.1) (3*(i+n)-1) := by
      ext <;> simp [lo,strand,n]
      omega
    have hu : hi i + v = strand true (a i+digit (h i)+v.1) (3*(i+n)+1) := by
      ext <;> simp [hi,strand,n]
      omega
    rw [hl,pair_lower] at hy
    rw [hu,pair_upper] at hz
    exact both_digits hy hz
  · rintro ⟨n,hn,hh⟩ p
    simp only [pairs,Set.mem_ofPred,Prod.fst_add,Prod.snd_add]
    constructor
    · rintro ⟨j,hj⟩
      obtain ⟨he,ha⟩ := hh (j-n)
      rw [sub_add_cancel] at he ha
      rw [he] at hj
      exact ⟨j-n,by omega⟩
    · rintro ⟨i,hi⟩
      obtain ⟨he,ha⟩ := hh i
      exact ⟨i+n,by rw [he];omega⟩

end Broadcast.Grid
