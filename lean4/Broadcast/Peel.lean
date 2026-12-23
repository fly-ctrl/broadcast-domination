import Broadcast.Dilate

/-! Eliminate slopes in a family of translated sums. If the
distinguished component has a nonzero period it can be handled
on a strip. A periodic difference suffices to obtain such a period. -/
open Finset
noncomputable section
namespace Broadcast.Raw
open Grid

def Small (f : Image) := ∃ B : ℕ, ∀ x, (f x).natAbs ≤ B
def Along (f : Image) (v : Pt) := ∀ x, f (x+v) = f x
def Periodic (f : Image) := ∃ n : ℕ, 0 < n ∧ ∀ v, Along f (n • v)
def diff (v : Pt) (f : Image) : Image := fun x => f (x+v)-f x

variable {u v : Pt} {f : Image} {t : ℕ}

theorem Along.neg (h : Along f u) : Along f (-u) := by
  intro x
  simpa using (h (x + -u)).symm

theorem Along.add (h : Along f u) (g : Along f v) : Along f (u+v) := by
  intro x; rw [← add_assoc,g,h]

theorem Along.nsmul (h : Along f u) (n : ℕ) : Along f (n • u) := by
  induction n with
  | zero => simp [Along]
  | succ n ih => rw [add_smul,one_smul]; exact ih.add h

theorem Along.zsmul (h : Along f u) (i : ℤ) : Along f (i • u) := by
  induction i using Int.induction_on with
  | zero => simp [Along]
  | succ i ih => rw [add_smul,one_smul]; exact ih.add h
  | pred i ih => rw [sub_smul,one_smul,sub_eq_add_neg]; exact ih.add h.neg

theorem Small.diff (h : Small f) (v : Pt) : Small (Raw.diff v f) := by
  obtain ⟨B,hB⟩ := h
  exact ⟨2*B,fun x => by have := hB (x+v); have := hB x; unfold Raw.diff; omega⟩

theorem Null.diff (h : Null t f) (v : Pt) : Null t (Raw.diff v f) := by
  intro x
  rw [sums]
  simp only [Raw.diff,mul_sub,sum_sub_distrib]
  simp_rw [add_right_comm x _ v]
  exact sub_eq_zero.mpr ((h (x+v)).trans (h x).symm)

theorem constant_step {x : Pt} (hf : Small f) {d : ℤ}
    (h : ∀ i : ℕ, diff u f (x+i • u) = d) : d = 0 := by
  obtain ⟨B,hB⟩ := hf
  have he (n : ℕ) : f (x+n • u) = f x + (n:ℤ)*d := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := h n
      unfold diff at hh
      rw [add_smul,one_smul,← add_assoc,Nat.cast_succ,add_mul,one_mul]
      omega
  have ha := hB (x+(2*B+1) • u)
  have hb := hB x
  rw [he] at ha
  rw [Int.natCast_add,Int.natCast_mul] at ha
  rcases lt_trichotomy d 0 with hd|hd|hd
  · have := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) (show 0 ≤ (2:ℤ)*B+1 by omega)
    norm_num at ha
    omega
  · exact hd
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) (show 0 ≤ (2:ℤ)*B+1 by omega)
    norm_num at ha
    omega

theorem one_period (hf : Small f) (h : Periodic (diff v f)) :
    ∃ n : ℕ, 0 < n ∧ Along f (n • v) := by
  obtain ⟨n,hn,hv⟩ := h
  have hx : Along (diff (n • v) f) v := by
    intro x
    have he := hv v x
    unfold diff at *
    rw [add_right_comm]
    omega
  refine ⟨n,hn,fun x => sub_eq_zero.mp ?_⟩
  exact constant_step (u := n • v) (x := x) hf fun i => (hx.nsmul n).nsmul i x

def StripPrinciple (t : ℕ) :=
  ∀ g, Small g → Null t g → ∀ u, u ≠ 0 → Along g u → Periodic g

theorem eliminate (hs : StripPrinciple t) (S : Finset Pt) (U : Pt → Pt)
    (h₀ : U 0 = 0) (hi : ∀ v, v ≠ 0 → U v ≠ 0) (g : Pt → Image)
    (hz : 0 ∈ S) (hg : Small (g 0)) (hg' : Null t (g 0))
    (h : ∀ n : ℕ, ∀ x, ∑ v ∈ S, g v (x+n • U v) = 0) : Periodic (g 0) := by
  induction S using Finset.strongInductionOn generalizing g with
  | _ S ih =>
    by_cases he : ∃ u ∈ S, u ≠ 0
    · obtain ⟨u,hu,hn⟩ := he
      let g' := fun v => diff (U v-U u) (g v)
      have hh (n : ℕ) (x : Pt) : ∑ v ∈ S.erase u, g' v (x+n • U v) = 0 := by
        have hv (v : Pt) : g' v (x+n • U v) =
            g v (x-U u+(n+1) • U v) - g v (x+n • U v) := by
          dsimp [g',diff]
          rw [add_smul,one_smul]
          congr 2
          abel
        have hh := sub_eq_zero.mpr ((h (n+1) (x-U u)).trans (h n x).symm)
        rw [← sum_sub_distrib] at hh
        simp_rw [← hv] at hh
        rw [← add_sum_erase _ _ hu,show g' u (x+n • U u) = 0 by simp [g',diff],zero_add] at hh
        exact hh
      have hd := ih (S.erase u) (erase_ssubset hu) g' (mem_erase.mpr ⟨Ne.symm hn,hz⟩)
        (hg.diff _) (hg'.diff _) hh
      obtain ⟨n,hp,hv⟩ := one_period hg hd
      apply hs _ hg hg' _ _ hv
      rw [h₀,zero_sub]
      exact smul_ne_zero hp.ne' (neg_ne_zero.mpr (hi u hn))
    · have hS : S = {0} := by
        ext x
        simp only [mem_singleton]
        exact ⟨fun hx => by_contra fun hh => he ⟨x,hx,hh⟩,fun e => e ▸ hz⟩
      have hzero (x : Pt) : g 0 x = 0 := by simpa [hS] using h 0 x
      exact ⟨1,by decide,fun v x => (hzero _).trans (hzero _).symm⟩

theorem periodic_of_null (ht : 0 < t) (hs : StripPrinciple t) (hf : Small f) (h : Null t f) :
    Periodic f := by
  obtain ⟨B,hB⟩ := hf
  let M := (∑ v ∈ radius t, kernel t v * B).factorial
  let g := fun v x => (kernel t v:ℤ)*f (x+v)
  have he : g 0 = fun x => (t:ℤ)*f x := by ext x; simp [g,kernel,power,Grid.dist]
  have hg : Small (g 0) := by
    rw [he]; exact ⟨t*B,fun x => by dsimp; rw [Int.natAbs_mul,Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ (hB x)⟩
  have hg' : Null t (g 0) := by
    intro x
    rw [he,sums]
    simp only [mul_left_comm _ (t:ℤ)]
    rw [← mul_sum]; exact mul_eq_zero_of_right _ (h x)
  have hu : ∀ n : ℕ, ∀ x, ∑ v ∈ radius t, g v (x+n • (M • v)) = 0 := by
    intro n x
    have hd := dilation hB h (by omega : 0 < 1+M*n)
      ((Nat.coprime_add_mul_left_left 1 M n).mpr (Nat.coprime_one_left _)) x
    apply Eq.trans _ hd
    unfold sums
    apply sum_congr rfl
    intro v _
    dsimp [g]
    rw [add_smul,one_smul,mul_comm M n,mul_smul]
    congr 2
    abel
  have hm : 0 < M := Nat.factorial_pos _
  obtain ⟨n,hn,hh⟩ := eliminate hs (radius t) (M • ·) (smul_zero M)
    (fun _ hv => smul_ne_zero hm.ne' hv) g (by simp [radius,Grid.dist]) hg hg' hu
  rw [he] at hh
  exact ⟨n,hn,fun v x => mul_left_cancel₀ (by exact_mod_cast ht.ne' : (t:ℤ) ≠ 0) (hh v x)⟩

end Broadcast.Raw
end
