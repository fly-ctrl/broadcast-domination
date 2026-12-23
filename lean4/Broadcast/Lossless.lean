import Broadcast.RawCriterion
/-! Section 19, strict capped counting. A hypothetical exact
configuration separates towers, and each point of the first
unsaturated shell has precisely one partner besides the centre. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid
open Shell

structure Lossless (t r k : ℕ) (T : Set Pt) : Prop where
  demand : 3≤r
  shell : 2≤k
  rel : t+1=k+r
  exactness : PerfectSignal t r r T

namespace Lossless
variable {t r k : ℕ} {T : Set Pt} {c p q u v : Pt}

def rest (t : ℕ) (T : Set Pt) (c p : Pt) := (nearby t T p).erase c

theorem in_rest (ht : 0<t) : q∈rest t T c p ↔ q≠c ∧ q∈T ∧ dist p q<t := by
  rw [rest,mem_erase,in_nearby]
  have hh : dist p q=dist q p := by simp [dist];omega
  have he : dist q p ≤ t-1 ↔ dist p q<t := by omega
  rw [he];tauto

variable (h : Lossless t r k T)
include h

theorem enough : 0<t := by have := h.rel;have := h.demand;omega

theorem has_center : ∃ c, c∈T := by
  have hh := h.exactness 0
  rw [receipt_sum] at hh
  by_contra! hn
  have he : nearby t T 0=∅ := by ext; simp [hn]
  rw [he,sum_empty] at hh
  have := h.demand;omega

theorem far (hc : c∈T) (hq : q∈T) (hne : q≠c) : t+k ≤ dist q c+1 := by
  obtain ⟨e,b,i,j,_,rfl⟩ := Shell.normalize c q
  rw [loc_norm]
  let x := min i (k-1)
  let y := min j (k-1-x)
  let p := loc c e b x y
  have hf := any_part (T:=T) (s:={loc c e b i j,c}) (by simp [hc,hq]) t r p
  rw [h.exactness p,sum_insert (by simpa using hne),sum_singleton] at hf
  unfold capped power p at hf
  rw [loc_dist,loc_norm] at hf
  have := h.demand; have := h.rel; have := h.shell
  unfold y x at hf
  omega

theorem rest_sum (hc : c∈T) (hp : dist p c<t) :
    (∑ q∈rest t T c p, capped t r p q) + capped t r p c = r := by
  have hh := h.exactness p
  have hm : c∈nearby t T p := in_nearby.mpr ⟨by unfold dist at *; omega,hc⟩
  rw [receipt_sum] at hh
  rw [rest,sum_erase_add _ _ hm,hh]

theorem one_remaining (hc : c∈T) (hp : dist p c=k) :
    ∑ q∈rest t T c p, capped t r p q=1 := by
  have := h.demand; have := h.rel
  have hh := h.rest_sum hc (by omega : dist p c<t)
  change (∑ q∈rest t T c p, capped t r p q) + min r (t-dist p c) = r at hh
  omega

theorem two_remaining (hc : c∈T) (hp : dist p c=k+1) :
    ∑ q∈rest t T c p, capped t r p q=2 := by
  have := h.demand; have := h.rel
  have hh := h.rest_sum hc (by omega : dist p c<t)
  change (∑ q∈rest t T c p, capped t r p q) + min r (t-dist p c) = r at hh
  omega

theorem one_partner (hc : c∈T) (hp : dist p c=k) :
    ∃! q, q∈rest t T c p := by
  have hh := h.one_remaining hc hp
  have he : (rest t T c p).Nonempty := by
    by_contra! hn;rw [hn,sum_empty] at hh;omega
  have hle : (rest t T c p).card≤1 := by
    rw [←hh,← sum_const_nat (s:=rest t T c p) (f:=fun _ => (1:ℕ)) (m:=1)
      (fun _ _ => rfl) |>.trans (mul_one _)]
    apply sum_le_sum
    intro u hu
    have he := (in_rest h.enough).mp hu
    have := h.demand;unfold capped power;omega
  obtain ⟨q,hq⟩ := he
  exact ⟨q,hq,fun u hu => card_le_one.mp hle _ hu _ hq⟩

end Lossless
end Broadcast.Grid
end
