import Broadcast.Templates
/-! The deterministic patterns of §§13–14. -/
open Finset
namespace Broadcast.Grid

theorem cyclic_periodic {l : ℕ} (hl : 0 < l) (a : ℤ) (R : Finset ℤ) :
    DoublyPeriodic (cyclic l a R) := by
  refine ⟨(l,0),(a,1),by simp [det];omega,?_,?_⟩
  · intro p
    change res l a (p+_) ∈ R ↔ res l a p ∈ R
    simp [res,add_sub_right_comm]
  · intro p
    change res l a (p+_) ∈ R ↔ res l a p ∈ R
    simp [res,mul_add]

def model17 := cyclic 17 4 {0,3,10}
def model13 := coset 0 (3,2) (-2,3)
def model10 := coset 0 (3,1) (-1,3)
def pattern6 : Finset Pt := {(0,0),(0,3),(1,4),(2,1),(3,2),(3,5),(4,4),(5,1)}
def atSix (x : Pt) : Bool := decide ((x.1%6,x.2%6) ∈ pattern6)
def model6 : Set Pt := {x | atSix x=true}

theorem cyclic13 : model13 = cyclic 13 8 {0} := by
  ext x
  simp only [model13,mem_coset,cyclic,Set.mem_ofPred,res,mem_singleton,
    zero_add,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  simp only [zsmul_eq_mul,Int.cast_id]
  constructor
  · rintro ⟨i,j,h⟩; omega
  · exact fun h => ⟨(3*x.1+2*x.2)/13,(-2*x.1+3*x.2)/13,by omega⟩

theorem cyclic10 : model10 = cyclic 10 3 {0} := by
  ext x
  simp only [model10,mem_coset,cyclic,Set.mem_ofPred,res,mem_singleton,
    zero_add,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  simp only [zsmul_eq_mul,Int.cast_id]
  constructor
  · rintro ⟨i,j,h⟩; omega
  · exact fun h => ⟨(3*x.1+x.2)/10,(-x.1+3*x.2)/10,by omega⟩

theorem best17 : Minimizer 3 3 model17 :=
  ⟨cyclic_periodic (by decide) _ _,mod17.1,mod17.2.trans exact33.symm⟩

set_option maxHeartbeats 1800000 in
theorem best13 : Minimizer 4 3 model13 := by
  rw [cyclic13]
  refine ⟨cyclic_periodic (by decide) _ _,cyclic_covers (by decide) _ _ _ _ Packed.vicinity
    (by decide +kernel),?_⟩
  rw [cyclic_density (by decide) _ (by decide +kernel),exact43]; norm_num

set_option maxHeartbeats 1800000 in
theorem best10 : Minimizer 4 4 model10 := by
  rw [cyclic10]
  refine ⟨cyclic_periodic (by decide) _ _,cyclic_covers (by decide) _ _ _ _ Packed.vicinity
    (by decide +kernel),?_⟩
  rw [cyclic_density (by decide) _ (by decide +kernel),exact44]; norm_num

set_option maxHeartbeats 1800000 in
theorem best6 : Minimizer 3 4 model6 := by
  have hp : IsPeriod model6 (6,0) := by intro p; simp [model6,atSix]
  have hq : IsPeriod model6 (0,6) := by intro p; simp [model6,atSix]
  refine ⟨⟨_,_,by decide,hp,hq⟩,?_,?_⟩
  · have check : ∀ i j : Fin 6, 4 ≤ ∑ q ∈ near2,
        if atSix (((i.val:ℤ),(j.val:ℤ))+q) then power 3 0 q else 0 := by decide +kernel
    intro x
    refine ⟨(near2.filter (fun q => atSix (x+q))).image (x+·),?_,?_⟩
    · intro y hy
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hq).2
    · rw [sum_image (fun _ _ _ _ he => add_left_cancel he),sum_filter]
      let i : Fin 6 := ⟨(x.1%6).toNat,by omega⟩
      let j : Fin 6 := ⟨(x.2%6).toNat,by omega⟩
      refine (check i j).trans_eq (sum_congr rfl ?_)
      intro q _
      have hi : (i.val:ℤ)=x.1%6 := by dsimp [i];omega
      have hj : (j.val:ℤ)=x.2%6 := by dsimp [j];omega
      simp [atSix,hi,hj,Int.emod_add_emod,power,dist]
  · have hs : sites model6 3 = (box 3).filter (fun p => atSix p) := by
      ext p; simp [model6]
    have he : ((box 3).filter (fun p => atSix p)).card=8 := by decide +kernel
    rw [density_period (n:=3) (by decide) (axis_repeats hp hq),hs,he,box_card,exact34]
    norm_num

end Broadcast.Grid
