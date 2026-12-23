import Broadcast.FiniteGrid
import Broadcast.GridLattice
import Broadcast.Exact33
/-! Rectangular periodization with no overlap between copies. This
proves the area bound even below the range of the boundary certificate. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Board
open Grid
variable {m n : ℕ} {x p : Pt} {S : Finset Pt}

def rem2 (m n : ℕ) (x : Pt) : Pt := (x.1%m,x.2%n)
def lift2 (m n : ℕ) (S : Finset Pt) := {x | rem2 m n x∈S}
def copies (m n : ℕ) (p : Pt) := coset p (m,0) (0,n)

theorem rem_inside (hm : 0<m) (hn : 0<n) (x : Pt) : rem2 m n x ∈ ground m n := by
  rw [mem_ground]
  exact ⟨⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩,
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩⟩

theorem copies_iff (hp : p∈ground m n) : x∈copies m n p ↔ rem2 m n x=p := by
  rw [mem_ground] at hp
  constructor
  · rintro ⟨i,j,rfl⟩
    simp [rem2,Int.emod_eq_of_lt hp.1.1 hp.1.2,Int.emod_eq_of_lt hp.2.1 hp.2.2]
  · rintro rfl
    refine ⟨x.1/m,x.2/n,?_⟩
    simp [rem2,Int.emod_add_mul_ediv,mul_comm]

theorem lifts (hs : S⊆ground m n) (x : Pt) :
    x∈lift2 m n S ↔ ∃ p∈S, x∈copies m n p := by
  constructor
  · exact fun h => ⟨_,h,(copies_iff (hs h)).mpr rfl⟩
  rintro ⟨p,hp,he⟩
  change rem2 m n x∈S
  rwa [(copies_iff (hs hp)).mp he]

theorem lift_density (hm : 0<m) (hn : 0<n) (hs : S⊆ground m n) :
    density (lift2 m n S) = S.card / ((m:ℝ)*n) := by
  have hd : det (m,0) (0,n) ≠ 0 := by simp [det,hm.ne',hn.ne']
  obtain ⟨k,hk,ht⟩ := (coset_periodic (p:=0) hd).square
  have hrep (p : Pt) : Repeats k (copies m n p) := by
    have ha (x : Pt) : x∈copies m n p ↔ x+ -p∈copies m n 0 := by
      simp only [copies,mem_coset,zero_add]
      refine exists_congr fun i => exists_congr fun j => ?_
      constructor <;> intro he
      · rw [←he];abel
      · rw [add_assoc,he];abel
    intro x;rw [ha,ha]
    exact repeats_add ht x (-p)
  have hl : Repeats k (lift2 m n S) := by
    intro x
    rw [lifts hs,lifts hs]
    exact exists_congr fun p => and_congr_right fun _ => hrep p x
  let parts := fun p => sites (copies m n p) k
  have he : sites (lift2 m n S) k = S.biUnion parts := by
    ext x
    simp only [mem_sites,lifts hs,mem_biUnion,parts]
    exact ⟨fun ⟨h,_,hu,hv⟩ => ⟨_,hu,h,hv⟩,fun ⟨_,hu,h,hv⟩ => ⟨h,_,hu,hv⟩⟩
  have hp : (S : Set Pt).PairwiseDisjoint parts := by
    intro p h₁ q h₂ hn
    apply disjoint_left.mpr
    intro x hx hy
    have ha := (copies_iff (hs h₁)).mp (mem_sites.mp hx).2
    have hb := (copies_iff (hs h₂)).mp (mem_sites.mp hy).2
    exact hn (ha.symm.trans hb)
  rw [density_period hk hl,he,card_biUnion hp,Nat.cast_sum,Finset.sum_div]
  have ha (p : Pt) : (↑(parts p).card:ℝ) / (box k).card = 1/((m:ℝ)*n) := by
    rw [show parts p = sites (copies m n p) k by rfl,← density_period hk (hrep p),copies,
      coset_density hd]
    simp [det,abs_of_nonneg]
  simp_rw [ha]
  simp [div_eq_mul_inv]

theorem lift_cover (hm : 0<m) (hn : 0<n) (hs : Cover m n S) : Covers 3 3 (lift2 m n S) := by
  intro x
  let a := rem2 m n x
  let f := fun p : Pt => p + (x-a)
  have hi : Function.Injective f := add_left_injective _
  refine ⟨S.image f,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    refine (lifts hs.1 _).mpr ⟨q,hq,?_⟩
    have he : x∈copies m n a := (copies_iff (rem_inside hm hn _)).mpr rfl
    obtain ⟨i,j,hij⟩ := he
    refine ⟨i,j,?_⟩
    unfold f;rw [←hij];abel
  · rw [sum_image hi.injOn]
    refine (hs.2 _ (rem_inside hm hn x)).trans_eq ?_
    apply sum_congr rfl
    intro p _
    simp [power,Grid.dist,f,a];omega

theorem area_bound (m n : ℕ) : 3*m*n ≤ 17*gamma 3 3 m n := by
  by_cases hm : 0<m
  · by_cases hn : 0<n
    · obtain ⟨S,hs,he⟩ := realized m n
      have h := delta_le (lift_cover hm hn hs)
      rw [exact33,lift_density hm hn hs.1,he,div_le_div_iff₀ (by norm_num) (by positivity),
        ← mul_assoc,mul_comm _ (17:ℝ)] at h
      exact_mod_cast h
    · have : n=0 := by omega
      simp [this]
  · have : m=0 := by omega
    simp [this]

end Broadcast.Board
end
