import Broadcast.FirstOpt
import Broadcast.BranchG
/-! Exact integral loss decomposition and exclusion of all but
two offsets. One unit of displacement matters for Theorem I. -/
namespace Broadcast.Grid.Index
variable {t r : ℕ} {p q z w j k v a m : ℤ}

def loss (t r : ℕ) (m : ℤ) := 9*(N t r)^2-32*e t r*(M t r+1)-16*m

structure Data (t r : ℕ) (p q z w j k v a : ℤ) : Prop where
  hj : 0 ≤ j
  hv : 0 ≤ v
  hu : 0 ≤ k+v
  ha : 0 ≤ a
  he : a%2=0
  hk : k < N t r
  hq : 0 ≤ q
  h₁ : p=q+2*j
  h₂ : q=M t r+e t r-4*j-k
  h₃ : w=M t r-q-v
  h₄ : z=2*M t r-p-q-w-a

theorem Case.data (h : Case t r p q z w) (hs : Project t r p q z w) (hw : D t r < w) :
    ∃ j k v a, Data t r p q z w j k v a := by
  obtain ⟨hu,hv⟩ := hs.2 hw
  have hh := hs.1
  have := h.hpq; have := h.hzw; have := h.le; have := h.hp; have := h.hq
  have := recombine t r; have := even_or_odd t r
  refine ⟨(p-q)/2,C t r-2*p-w-(M t r-q-w),M t r-q-w,2*M t r-p-q-w-z,?_⟩
  constructor <;> first | omega | (unfold N; omega)

namespace Data
variable (h : Data t r p q z w j k v a)
include h

theorem equation :
    loss t r (H p q z w) = (3*N t r-16*j)^2 + 32*k^2-32*k*(N t r-6*j)+32*j*v+16*q*a := by
  rw [loss,H,h.h₄,h.h₁,h.h₃,h.h₂]
  unfold N
  rcases even_or_odd t r with he|he <;> rw [he] <;> ring

theorem pos (hk : 0 < k) : 4*(N t r-1) ≤ loss t r (H p q z w) := by
  rw [h.equation]
  have ha := mul_nonneg (show 0 ≤ k-1 by omega) (show 0 ≤ N t r-k-1 by have := h.hk; omega)
  linarith only [ha,mul_nonneg h.hj h.hv,mul_nonneg h.hq h.ha,sq_nonneg (3*N t r-16*j-6*k)]

theorem neg :
    (3*N t r-16*j-5*k)^2 - 2*k*N t r+7*k^2 ≤ loss t r (H p q z w) := by
  rw [h.equation]
  linarith only [mul_nonneg h.hj h.hu,mul_nonneg h.hq h.ha]

theorem zero (hk : k=0) (ht : 33 ≤ N t r)
    (hl : loss t r (H p q z w) < 4*(N t r-1)) : v=0 ∧ a=0 := by
  have hh := h.equation
  rw [hk] at hh
  constructor
  · by_contra! hn
    linarith only [hh,hl,ht,mul_nonneg h.hj (show 0 ≤ v-1 by have := h.hv; omega),
      mul_nonneg h.hq h.ha,sq_nonneg (3*N t r-16*j-1)]
  · by_contra! hn
    have he : q = N t r-e t r-4*j := by have := h.h₂; unfold N; omega
    have hu : e t r ≤ 1 := by have := even_or_odd t r; omega
    linarith only [hh,hl,ht,hu,he,mul_nonneg h.hj h.hv,
      mul_nonneg h.hq (show 0 ≤ a-2 by have := h.ha; have := h.he; omega),
      sq_nonneg (3*N t r-16*j+4)]

theorem split (ht : 33 ≤ N t r) (hl : loss t r (H p q z w) < 4*(N t r-1)) :
    (k=0 ∧ v=0 ∧ a=0) ∨
    ((3*N t r+5-16*j)^2+2*N t r+7 ≤ loss t r (H p q z w)) := by
  have hk : k ≤ 0 := le_of_not_gt fun hu => hl.not_ge (h.pos hu)
  by_cases hx : k=0
  · exact .inl ⟨hx,h.zero hx ht hl⟩
  have he := h.neg
  by_cases hy : k= -1
  · right
    rw [hy] at he
    linarith only [he]
  · linarith only [hl,ht,he,sq_nonneg (3*N t r-16*j-5*k),sq_nonneg k,
      mul_nonneg (show 0 ≤ -2-k by omega) (show 0 ≤ N t r by omega)]

end Data

def Second (t r : ℕ) (p q z w j : ℤ) :=
  p=P₂ t r j ∧ q=Q₂ t r j ∧ z=Z₂ t r j ∧ w=W₂ t r j

theorem Second.score (h : Second t r p q z w j) : H p q z w = Index.score t r j := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  exact second_H ..

theorem Second.opt (h : Second t r p q z w j) : H p q z w ≤ H₂ t r :=
  h.score.le.trans (best_score ..).1

theorem Range.nlarge (h : Range t r) (ht : 22 ≤ t) : 33 ≤ N t r := by
  have := h.cmin; unfold N M e; omega

theorem Case.offset (h : Case t r p q z w) (hs : Project t r p q z w) (hw : D t r < w)
    (ht : 22 ≤ t) (hl : loss t r (H p q z w) < 4*(N t r-1)) :
    ∃ j, Second t r p q z w j ∨
      (3*N t r+5-16*j)^2+2*N t r+7 ≤ loss t r (H p q z w) := by
  obtain ⟨j,k,v,a,ha⟩ := h.data hs hw
  refine ⟨j,?_⟩
  rcases ha.split (h.toRange.nlarge ht) hl with ⟨rfl,rfl,rfl⟩|hh
  · obtain ⟨_,_,_,_,_,_,_,h₁,h₂,h₃,h₄⟩ := ha
    left; unfold Second P₂ Q₂ Z₂ W₂; omega
  · exact .inr hh

theorem loss_at (t r : ℕ) : loss t r (H₂ t r) ≤ 64 := by
  have hh : loss t r (H₂ t r) = (3*N t r-16*d t r)^2 := by
    unfold loss; have he := score_loss t r (d t r); change 16*H₂ t r=_ at he; linarith only [he]
  rw [hh,← show (8:ℤ)^2=64 by decide,sq_le_sq,abs_of_pos (by decide : 0<(8:ℤ)),abs_le]
  exact near_d ..

theorem Case.long_second (h : Case t r p q z w) (hs : Project t r p q z w) (hw : D t r < w)
    (ht : 22 ≤ t) (hl : loss t r (H p q z w) < 2*N t r+7) :
    ∃ j, Second t r p q z w j := by
  have hn := h.toRange.nlarge ht
  obtain ⟨j,hj⟩ := h.offset hs hw ht (by omega)
  exact ⟨j,hj.resolve_right (by intro hh; linarith only [hh,hl,sq_nonneg (3*N t r+5-16*j)])⟩

end Broadcast.Grid.Index
