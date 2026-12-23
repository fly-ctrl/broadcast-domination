import Broadcast.ExactG
/-! §§26,28. Count tuples, allowing multiple descriptions of the
same lattice up to symmetry, but never counting any tuple twice at
a fixed parameter pair. The size of the old search is irrelevant. -/
open Finset
namespace Broadcast.Grid.Index
namespace SmallWinners
abbrev Tuple := ℤ × ℤ × ℤ × ℤ
variable {t r : ℕ} {p q z w : ℤ}

def horizontal (t r : ℕ) : Finset Tuple :=
  let a := D t r
  let m := half r
  if t=r then {(a,m,m,a),(a,m-1,m+1,a),(a,m+1,m-1,a)} else ∅

def tilted (t r : ℕ) (j : ℤ) : Tuple := (P₂ t r j,Q₂ t r j,Z₂ t r j,W₂ t r j)
def rounded (t r : ℕ) : Finset Tuple :=
  if H₁ t r ≤ H₂ t r then {tilted t r (d t r),tilted t r (d t r-1)} else ∅
def special (t r : ℕ) : Finset Tuple :=
  if t=r then {(2,0,1,5),(4,0,1,5),(4,0,3,5),(4,0,1,7),(14,4,9,17),(15,5,10,18)} else ∅

def valid (t r : ℕ) (a : Tuple) : Prop :=
  let (p,q,z,w) := a
  p≤t ∧ p%2=q%2 ∧ z%2=w%2 ∧ 0<p ∧ 0≤q ∧ 0≤z ∧ q≤p ∧ z<p ∧ p≤w ∧ saved t r p q z w
instance (t r : ℕ) (a : Tuple) : Decidable (valid t r a) := by
  unfold valid
  dsimp only
  infer_instance

def winners (t r : ℕ) : Finset Tuple :=
  (horizontal t r ∪ rounded t r ∪ special t r).filter (valid t r)

theorem listed_candidates (hr : 3≤r) (ht : r≤t) (hp : p≤t) (h : Listed t r p q z w) :
    (p,q,z,w) ∈ horizontal t r ∪ rounded t r ∪ special t r ∧ saved t r p q z w := by
  have he := (h.correct ⟨by omega,by omega,ht⟩).2
  simp only [mem_union,saved,he,true_and]
  rcases h with ⟨_,hf,hq⟩|⟨hs,j,hb,hn⟩|hx
  · have hm : t=r := by have hh := hf.1;unfold D at hh;omega
    refine ⟨.inl (.inl ?_),.inl hf⟩
    have hh := hf.widths hr hq
    simp only [horizontal,if_pos hm,mem_insert,mem_singleton,Prod.mk.injEq,hf.1,hf.2.1]
    tauto
  · have hj : j=d t r ∨ j=d t r-1 := by
      have he := rounding t r;unfold Near at hn;omega
    have he : (p-q)/2=j := by
      rw [hb.1,hb.2.1,P₂,Q₂];omega
    refine ⟨.inl (.inr ?_),.inr (.inl (he.symm ▸ hb))⟩
    rw [rounded,if_pos hs,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
    rcases hj with rfl|rfl <;> simp [tilted]
  · refine ⟨.inr ?_,.inr (.inr hx)⟩
    rw [special,if_pos hx.1]
    rcases hx.2 with ⟨_,rfl,rfl,rfl,rfl⟩|⟨_,rfl,rfl,rfl|rfl,rfl⟩|⟨_,rfl,rfl,rfl,rfl⟩|
      ⟨_,rfl,rfl,rfl,rfl⟩|⟨_,rfl,rfl,rfl,rfl⟩ <;> decide +kernel

theorem mem_winners (hr : 3≤r) (ht : r≤t) :
    (p,q,z,w) ∈ winners t r ↔ Normal p q z w ∧ p≤t ∧
      Covers t r (form p q z w) ∧ best t r≤H p q z w := by
  have hr' : Range t r := ⟨by omega,by omega,ht⟩
  rw [winners,mem_filter]
  constructor
  · rintro ⟨_,hp,hpq,hzw,hp',hq,hz,hl,hs,hw,he,h⟩
    have hh : Listed t r p q z w := by
      rcases h with h|h|h
      · exact Families.listed (.inl h) he.ge
      · exact Families.listed (.inr ⟨_,h⟩) he.ge
      · exact .inr (.inr h)
    exact ⟨⟨⟨hpq,hzw⟩,hp',hq,hz,hl,hs,hw⟩,hp,(hh.correct hr').1,he.ge⟩
  · rintro ⟨hn,hp,hc,he⟩
    have hg : Case t r p q z w := ⟨hr',hn,hc⟩
    have hh : Listed t r p q z w := ((hg.maximum he).resolve_left (by rintro ⟨h,_⟩;omega)).2
    obtain ⟨ha,hb⟩ := listed_candidates hr ht hp hh
    exact ⟨ha,hp,hn.hpq,hn.hzw,hn.hp,hn.hq,hn.hz,hn.le,hn.lt,hn.hw,hb⟩

end SmallWinners
end Broadcast.Grid.Index
