import Broadcast.StandardLong
import Broadcast.ExactB
/-! Section 16, unrestricted optimality for standard patterns at small demands. -/
noncomputable section
namespace Broadcast.Grid
open Shell
variable {t r : ℕ}

theorem standard_denominator {a b : ℕ} (hb : 0 < b)
    (he : delta t r = (a:ℝ)/b) {l : ℕ} {h : ℤ} (hl : 0 < l)
    (ho : density (cyclic l h {0}) = delta t r) : b = a*l := by
  rw [cyclic_density hl h (by simp;omega),Finset.card_singleton,Nat.cast_one,he,
      div_eq_div_iff (by positivity) (by positivity),one_mul] at ho
  exact_mod_cast ho

theorem not_standard23 : ¬ StandardOpt 2 3 := by
  rintro ⟨_,⟨l,h,hl,rfl⟩,hc,ho⟩
  have he := standard_denominator (a:=1) (b:=2) (by decide) (by simpa using exact23) hl ho
  have hl' : l=2 := by omega
  subst l
  let T := cyclic 2 h {0}
  have hm : X T 0 0=1 ∧ X T 2 0=1 ∧ X T 0 2=1 := by
    have hh : (2:ℤ) ∣ h*2 := dvd_mul_left _ _
    simp [X,T,congruence,hh]
  obtain ⟨s,hs|hs⟩ := (classify23 T).mp ⟨cyclic_periodic hl _ _,hc,ho⟩
  all_goals
    simp only [hs,flip,Rule.band] at hm
    split_ifs at hm <;> norm_num at hm
    omega

theorem standard_shell (a : Spec) (he : ∀ T, Minimizer t r T ↔ ∃ p b, T=a.model p b) :
    StandardOpt t r ↔ Int.gcd a.k (a.r-2:ℤ) = 1 := by
  rw [← Index.gcd_shift _ _ 1,show (a.r:ℤ)-2+1*a.k=a.long by rw [a.long_eq];omega]
  constructor
  · rintro ⟨_,hs,hc,ho⟩
    obtain ⟨p,b,rfl⟩ := (he _).mp ⟨hs.periodic,hc,ho⟩
    have hh := hs.projection
    cases b
    · rw [Int.gcd_comm];exact hh
    exact hh
  · intro hg
    exact ⟨_,standard_from (a.det_ne true) hg,((he _).mpr ⟨0,true,rfl⟩).2⟩

theorem standard_three (ht : 2 ≤ t) : StandardOpt t 3 ↔ 4 ≤ t := by
  rcases show t=2 ∨ t=3 ∨ t=4 ∨ 5≤t by omega with rfl|rfl|rfl|h
  · simp [not_standard23]
  · refine iff_of_false ?_ (by decide)
    rintro ⟨_,⟨l,h,hl,rfl⟩,_,ho⟩
    have := standard_denominator (a:=3) (b:=17) (by decide) (by norm_num [exact33]) hl ho
    omega
  · exact iff_of_true ⟨_,⟨13,8,by decide,cyclic13⟩,best13.2⟩ le_rfl
  · rw [standard_shell _ (classify_three_long h)]
    change Nat.Coprime (t-2) 1 ↔ _
    simp;omega

theorem standard_four (ht : 2 ≤ t) : StandardOpt t 4 ↔ 4 ≤ t ∧ t%2=0 := by
  rcases show t=2 ∨ t=3 ∨ t=4 ∨ 5≤t by omega with rfl|rfl|rfl|h
  · refine iff_of_false ?_ (by decide)
    rintro ⟨_,⟨l,h,hl,rfl⟩,_,ho⟩
    have := standard_denominator (a:=2) (b:=3) (by decide) (by norm_num [exact24]) hl ho
    omega
  · refine iff_of_false ?_ (by decide)
    rintro ⟨_,⟨l,h,hl,rfl⟩,_,ho⟩
    have := standard_denominator (a:=2) (b:=9) (by decide) (by norm_num [exact34]) hl ho
    omega
  · exact iff_of_true ⟨_,⟨10,3,by decide,cyclic10⟩,best10.2⟩ (by decide)
  · rw [standard_shell _ (classify_four_long h)]
    change Nat.Coprime (t-3) 2 ↔ _
    rw [Nat.coprime_two_right,Nat.odd_iff];omega

end Broadcast.Grid
end
