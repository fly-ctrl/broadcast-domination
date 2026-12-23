import Broadcast.PeriodBoard
/-! The short counterexample in §15. Only the mod-17 pattern and the
perimeter are used for this upper bound. No edge masks. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Board
open Grid
namespace Plain
variable {n : ℕ} {p q : Pt}

def inner (n : ℕ) : Finset Pt := Ico (1:ℤ) (n-1) ×ˢ Ico (1:ℤ) (n-1)
def border (n : ℕ) := ground n n \ inner n
def core (n : ℕ) := (ground n n).filter (· ∈ cyclic 17 4 {0,3,10})
def pattern (n : ℕ) := core n ∪ border n

@[simp] theorem inner_mem : p∈inner n ↔
    (1≤p.1 ∧ p.1<n-1) ∧ (1≤p.2 ∧ p.2<n-1) := by simp [inner]
@[simp] theorem border_mem : p∈border n ↔
    ((0≤p.1 ∧ p.1<n) ∧ (0≤p.2 ∧ p.2<n)) ∧ ¬((1≤p.1 ∧ p.1<n-1) ∧ (1≤p.2 ∧ p.2<n-1)) := by
  simp only [border,mem_sdiff,mem_ground,inner_mem]

theorem boundary_count (hn : 2≤n) : (border n).card=4*n-4 := by
  have hi : inner n ⊆ ground n n := by
    intro x hx
    rw [mem_ground];rw [inner_mem] at hx;omega
  rw [border,card_sdiff_of_subset hi,size_ground,inner,card_product,Int.card_Ico,
    show ((n:ℤ)-1-1).toNat=n-2 by omega]
  have he : (n-2)*(n-2)+4*n=n*n+4 := by
    have : n-2+2=n := by omega
    nth_rw 3 4 5 [←this]
    ring
  omega

theorem core_count (hn : 0<n) (hd : 17 ∣ n) : 17*(core n).card=3*n*n := by
  have hh := lift_density hn hn (show core n ⊆ ground n n from filter_subset _ _)
  have he : lift2 n n (core n) = cyclic 17 4 {0,3,10} := by
    ext x
    change rem2 n n x ∈ core n ↔ _
    have hw (i : ℤ) : i%n%17=i%17 := Int.emod_emod_of_dvd i (by exact_mod_cast hd)
    have hz : res 17 4 (rem2 n n x) = res 17 4 x := by
      simp only [res,rem2,Nat.cast_ofNat]
      rw [Int.sub_emod,Int.mul_emod,hw,hw,←Int.mul_emod,←Int.sub_emod]
    rw [core,mem_filter,and_iff_right (rem_inside hn hn x)]
    simp only [cyclic,Set.mem_ofPred_eq,hz]
  rw [he,mod17.2,div_eq_div_iff (by norm_num) (by positivity),←mul_assoc,
    mul_comm _ (17:ℝ)] at hh
  exact_mod_cast hh.symm

theorem at_rim {x y : Pt} (hx : x∈border n) (hy : y∈border n) (hne : x≠y)
    (h₁ : Grid.dist p x=1) (h₂ : Grid.dist p y=2) :
    3 ≤ ∑ q∈pattern n, power 3 p q := by
  have hs : ({x,y}:Finset Pt) ⊆ pattern n := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    exact mem_union_right _ (by rcases hz with rfl|rfl <;> assumption)
  refine le_trans ?_ (sum_le_sum_of_subset hs)
  simp [hne,power,h₁,h₂]

theorem deep (h₁ : 2≤p.1) (h₂ : p.1<n-2) (h₃ : 2≤p.2) (h₄ : p.2<n-2) :
    3 ≤ ∑ q∈pattern n, power 3 p q := by
  obtain ⟨s,hs,hr⟩ := mod17.1 p
  refine hr.trans (total_le ?_)
  intro q hq h
  refine mem_union_left _ (mem_filter.mpr ⟨?_,hs q hq⟩)
  rw [mem_ground]
  unfold power Grid.dist at h;omega

theorem cover (n : ℕ) : Cover n n (pattern n) := by
  refine ⟨union_subset (filter_subset _ _) sdiff_subset,?_⟩
  intro p hp
  by_cases hi : p∈inner n
  · rw [inner_mem] at hi
    rcases show p.1=1 ∨ p.2=1 ∨ p.1=n-2 ∨ p.2=n-2 ∨
        (2≤p.1 ∧ p.1<n-2 ∧ 2≤p.2 ∧ p.2<n-2) by omega with h|h|h|h|⟨h₁,h₂,h₃,h₄⟩
    · apply at_rim (x:=(0,p.2)) (y:=(0,p.2+1)) <;> simp [Grid.dist] <;> omega
    · apply at_rim (x:=(p.1,0)) (y:=(p.1+1,0)) <;> simp [Grid.dist] <;> omega
    · apply at_rim (x:=(n-1,p.2)) (y:=(n-1,p.2+1)) <;> simp [Grid.dist] <;> omega
    · apply at_rim (x:=(p.1,n-1)) (y:=(p.1+1,n-1)) <;> simp [Grid.dist] <;> omega
    · exact deep h₁ h₂ h₃ h₄
  have hh : p∈pattern n := mem_union_right _ (mem_sdiff.mpr ⟨hp,hi⟩)
  simpa [power,Grid.dist] using single_le_sum (f:=power 3 p) (fun _ _ => Nat.zero_le _) hh

theorem short_counterexample (hn : 137≤n) (hd : 17 ∣ n) :
    gamma 3 3 n n ≤ (pattern n).card ∧ (pattern n).card ≤ 3*n*n/17+4*n-4 ∧
    3*n*n/17+4*n-4 < old n n := by
  refine ⟨gamma_le (cover n),?_,?_⟩
  · have h := card_union_le (core n) (border n)
    rw [boundary_count (by omega)] at h
    have := core_count (by omega : 0<n) hd
    unfold pattern;omega
  · have he : 15*n*n+340*n+85 ≤ 17*((n+2)*(n+2)) := by nlinarith
    unfold old
    rw [show 15*n*n=5*(3*n*n) by ring] at he
    omega

end Plain
end Broadcast.Board
end
