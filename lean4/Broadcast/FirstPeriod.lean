import Broadcast.Slab
import Broadcast.Compass

/-! Automatic periodicity for the raw square-grid kernel. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Raw
open Grid
variable {A B : ℤ} {k t : ℕ} {f : Image}

theorem uniform (ha : 0 < A) (h : Along f (A,B)) {c : ℤ} (hc : 0 < c)
    (hv : Along f (up c)) : Periodic f := by
  refine ⟨(A*c).toNat,by have := mul_pos ha hc; omega,fun p => ?_⟩
  have he : (A*c).toNat • p = (c*p.1) • (A,B) + (A*p.2-B*p.1) • up c := by
    ext <;> simp [up,Int.toNat_of_nonneg (mul_pos ha hc).le] <;> ring
  rw [he]; exact (h.zsmul _).add (hv.zsmul _)

theorem second_period (hk : 1 ≤ k) (ha : 0 < A) (hb : 0 ≤ B) (hab : B ≤ A)
    (hf : Small f) (h : Null (k+1) f) (hu : Along f (A,B)) : Periodic f := by
  obtain ⟨i,j,hn,he⟩ := band_repeat ha hf hu (2*A*k)
  let v := up i - up j
  let f' := fun x => f (x+up j)
  have hf' : Small f' := by obtain ⟨C,hC⟩ := hf; exact ⟨C,fun _ => hC _⟩
  have hh : Null (k+1) f' := h.move _
  have hv : ∀ x, diff v f' x = 0 := by
    apply vanish hk ha hb hab (hf'.diff v) (hh.diff v)
    intro p hl hr
    dsimp [diff,f',v]
    rw [add_assoc,sub_add_cancel,he p hl hr,sub_self]
  have hs : Along f (up (i-j)) := by
    intro p
    have hq := hv (p-up j)
    dsimp [diff,f',v] at hq
    rw [show p-up j+(up i-up j)+up j = p+up (i-j) by simp [up,Prod.ext_iff]; omega,
        sub_add_cancel] at hq
    exact sub_eq_zero.mp hq
  rcases lt_or_gt_of_ne hn with hl|hl
  · exact uniform ha hu (sub_pos.mpr hl) (by simpa [up] using hs.neg)
  · exact uniform ha hu (sub_pos.mpr hl) hs

open Shell

theorem oriented (e : Dir) (b : Bool) :
    let g := fun x : Pt => loc 0 e b x.1 x.2
    Function.Bijective g ∧ (∀ u v, g (u+v) = g u+g v) ∧ (∀ u, Grid.dist (g u) 0 = Grid.dist u 0) := by
  dsimp only
  refine ⟨⟨fun _ _ he => Prod.ext_iff.mpr (loc_inj.mp he),fun q => ?_⟩,?_,?_⟩
  · obtain ⟨x,y,h⟩ := local_coords 0 e b q
    exact ⟨(x,y),h⟩
  · intro u v
    rcases e with ⟨i,j⟩
    cases i <;> cases j <;> cases b <;> simp [loc,sg,Prod.ext_iff] <;> omega
  · intro u; rw [loc_norm]; simp [Grid.dist]

theorem strip (ht : 2 ≤ t) : StripPrinciple t := by
  intro f hf hh u hu h
  obtain ⟨e,b,i,j,hj,he⟩ := normalize 0 u
  let g := fun x : Pt => loc 0 e b x.1 x.2
  have hg : Function.Bijective g ∧ (∀ u v, g (u+v) = g u+g v) ∧
      (∀ u, Grid.dist (g u) 0 = Grid.dist u 0) := oriented e b
  have hi : 0 < i := by
    by_contra! ha
    rw [show i = 0 by omega,show j = 0 by omega] at he
    exact hu (by simpa using he.symm)
  have hs : Small (fun p => f (g p)) := by obtain ⟨C,hC⟩ := hf; exact ⟨C,fun _ => hC _⟩
  have hn := hh.change hg.1 hg.2.1 hg.2.2
  have hx : Along (fun p => f (g p)) ((i:ℤ),(j:ℤ)) := by
    intro x
    dsimp only
    rw [hg.2.1,show g (i,j) = u from he,h]
  obtain _|k := t
  · omega
  obtain ⟨n,hn,hw⟩ := second_period (by omega : 1 ≤ k) (by omega) (by omega) (by omega) hs hn hx
  have hm (v : Pt) (m : ℕ) : g (m • v) = m • g v := by
    induction m with
    | zero => simp [g]
    | succ m ih => rw [add_smul,one_smul,hg.2.1,ih,add_smul,one_smul]
  refine ⟨n,hn,fun v x => ?_⟩
  obtain ⟨z,rfl⟩ := hg.1.2 v
  obtain ⟨y,rfl⟩ := hg.1.2 x
  rw [← hm,← hg.2.1]
  exact hw z y

theorem automatic (ht : 2 ≤ t) (hf : Small f) (h : Null t f) : Periodic f :=
  periodic_of_null (by omega) (strip ht) hf h

end Broadcast.Raw

namespace Broadcast.Grid
open Raw

def bit (T : Set Pt) (x : Pt) : ℕ := if x ∈ T then 1 else 0
def rawSignal (t : ℕ) (T : Set Pt) (x : Pt) :=
  ∑ v ∈ radius t, kernel t v * bit T (x+v)
def ConstantRaw (t : ℕ) (T : Set Pt) := ∃ r : ℕ, ∀ x, rawSignal t T x = r

theorem bit_eq {T : Set Pt} {p q : Pt} : bit T p = bit T q ↔ (p ∈ T ↔ q ∈ T) := by
  unfold bit; split_ifs <;> simp_all

theorem first_period {t : ℕ} (ht : 2 ≤ t) {T : Set Pt} (h : ConstantRaw t T) :
    ∃ n : ℕ, 0 < n ∧ ∀ v, IsPeriod T (n • v) := by
  obtain ⟨r,hr⟩ := h
  let M := ∑ v ∈ radius t, kernel t v
  let f : Image := fun x => (M:ℤ)*bit T x - r
  have hm : 0 < M := by
    apply lt_of_lt_of_le _ (single_le_sum (f := kernel t) (by intros; omega)
      (show (0:Pt) ∈ radius t by simp [radius,Grid.dist]))
    simp [kernel,power,Grid.dist]; omega
  have hf : Small f := by
    refine ⟨M+r,fun x => ?_⟩
    unfold f bit
    split <;> simp only [Nat.cast_zero,Nat.cast_one,mul_one,mul_zero] <;> omega
  have hn : Null t f := by
    intro x
    simp only [sums,one_smul,f,mul_sub,sum_sub_distrib,mul_left_comm _ (M:ℤ),← mul_sum,← sum_mul]
    have he : (∑ v ∈ radius t, (kernel t v:ℤ)*bit T (x+v)) = (r:ℤ) := by
      exact_mod_cast hr x
    have he' : ∑ v ∈ radius t, (kernel t v:ℤ) = (M:ℤ) := by simp [M]
    rw [he,he',sub_self]
  obtain ⟨n,hp,hv⟩ := automatic ht hf hn
  refine ⟨n,hp,fun v x => bit_eq.mp ?_⟩
  have he := hv v x
  unfold f at he
  have hi := mul_left_cancel₀ (by exact_mod_cast hm.ne' : (M:ℤ) ≠ 0) (sub_left_inj.mp he)
  exact_mod_cast hi

end Broadcast.Grid
end
