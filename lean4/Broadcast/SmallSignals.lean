import Broadcast.OriginalComparisons
import Broadcast.ClassTwo
/-! Exact signals of the three modular examples in §§12,14,
including the smaller counterexample; full support, no truncation. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid
open Raw

theorem radius2 : radius 2 = near := by
  apply eq_of_subset_of_card_le
  · intro v hv
    apply near_complete
    rw [radius,mem_diamond] at hv
    simp [power,dist] at *
    omega
  · rw [radius,diamond_card]
    decide +kernel

theorem radius3 : radius 3 = near2 := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · intro v hv
    rw [radius,mem_diamond]
    exact (show ∀ v∈near2, dist v 0 ≤ 2 by decide +kernel) v hv
  · rw [radius,diamond_card]
    decide +kernel

def byPhase (m : ℕ) (a : ℤ) (R : Finset ℤ) (i : ℤ) :=
  ∑ q∈near2, if ((i+(q.1-a*q.2))%(m:ℤ))∈R then power 3 0 q else 0

theorem byPhase_eq {m : ℕ} (hm : 0<m) (a : ℤ) (R : Finset ℤ)
    (f : ℤ → ℕ) (he : ∀ i : Fin m, byPhase m a R i.val = f i.val) (p : Pt) :
    rawSignal 3 (cyclic m a R) p = f (res m a p) := by
  have hp : (0:ℤ)≤res m a p := Int.emod_nonneg _ (by omega)
  have hl : res m a p<m := Int.emod_lt_of_pos _ (by omega)
  let i : Fin m := ⟨(res m a p).toNat,by omega⟩
  have hi : (i.val:ℤ)=res m a p := by dsimp [i];omega
  rw [←hi,←he i,rawSignal,radius3,byPhase]
  apply sum_congr rfl
  intro q _
  have hd : res m a (p+q) = (i.val+(q.1-a*q.2))%(m:ℤ) := by
    rw [hi,res,res,Int.emod_add_emod]
    simp only [Prod.fst_add,Prod.snd_add]
    congr 1
    ring
  simp only [bit,cyclic,Set.mem_ofPred_eq,hd,kernel,mul_ite,mul_one,mul_zero]

theorem signals17 (p : Pt) :
    rawSignal 3 (cyclic 17 4 {0,3,10}) p =
      if res 17 4 p = 16 ∨ res 17 4 p ≤ 4 then 4 else 3 :=
  byPhase_eq (by decide) 4 _ (fun i => if i=16 ∨ i≤4 then 4 else 3) (by decide +kernel) p

theorem signals11 (p : Pt) :
    rawSignal 3 (cyclic 11 3 {0,4}) p = if res 11 3 p ≤ 4 then 4 else 3 :=
  byPhase_eq (by decide) 3 _ (fun i => if i≤4 then 4 else 3) (by decide +kernel) p

theorem signals9 (p : Pt) :
    rawSignal 3 (cyclic 9 2 {0,4}) p = if res 9 2 p = 2 then 6 else 4 :=
  byPhase_eq (by decide) 2 _ (fun i => if i=2 then 6 else 4) (by decide +kernel) p

theorem mod11 :
    Covers 3 3 (cyclic 11 3 {0,4}) ∧ density (cyclic 11 3 {0,4})=2/11 ∧
    density (cyclic 11 3 {0,4})<delta 2 1 := by
  have he : density (cyclic 11 3 {0,4})=2/11 := by
    rw [cyclic_density (by decide) _ (by decide +kernel),
        show ({0,4} : Finset ℤ).card=2 by decide +kernel]
    norm_num
  refine ⟨raw_iff.mpr ?_,he,by rw [he,exact21];norm_num⟩
  intro p
  rw [signals11];split <;> decide

theorem two_cross (T : Set Pt) (x y : ℤ) :
    rawSignal 2 T (x,y) = cross (X T) x y := by
  rw [rawSignal,radius2]
  simp [near,kernel,bit,power,dist,cross,X,sub_eq_add_neg,Prod.ext_iff]
  omega

end Broadcast.Grid
end
