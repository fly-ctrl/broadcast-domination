import Broadcast.Truncate
import Broadcast.RimProof
import Broadcast.RimSize
/-! Transfer from each quadrant to the original finite board. -/
open Finset
noncomputable section
namespace Broadcast.Board.Rim
open Grid

def towers (m n : ℕ) (h : Bool) (s : ℤ) :=
  (ground m n).filter fun p => tile m n h s p.1 p.2

theorem total (m n : ℕ) (h : Bool) (s : ℤ) :
    (towers m n h s).card = size m n h s := by
  have he (v : Bool) : v.toNat = if v then 1 else 0 := by cases v <;> rfl
  have hh := ground_sum m n (fun p => (tile m n h s p.1 p.2).toNat)
  rw [size,← hh]
  simp [he,towers]

def offset (p : Pt) (l b : Bool) (d : Pt) : Pt :=
  (p.1+signed l d.1,p.2+signed b d.2)

theorem offset_injective (p : Pt) (l b : Bool) : Function.Injective (offset p l b) := by
  intro x y he
  cases l <;> cases b <;> simpa [offset,signed,Prod.ext_iff] using he

theorem offset_power (p : Pt) (l b : Bool) (d : Pt) :
    power 3 p (offset p l b d) = power 3 0 d := by
  cases l <;> cases b <;> simp [power,Grid.dist,offset,signed]

theorem valid_coord (m : ℕ) (b : Bool) (x : ℤ)
    (h : 0 ≤ inward m b x) (hh : inward m b x ≤ (m:ℤ)-7) : 0 ≤ x ∧ x<m := by
  cases b <;> simp [inward,signed,base] at h hh <;> omega

theorem cover {m n : ℕ} (hm : 16 ≤ m) (hn : 16 ≤ n) (h : Bool) (s : ℤ) :
    Cover m n (towers m n h s) := by
  refine ⟨filter_subset _ _,?_⟩
  intro p hp
  rw [mem_ground] at hp
  let l := decide (p.1<8)
  let b := decide (p.2<8)
  let i := inward m l p.1
  let j := inward n b p.2
  let f (d : Pt) := core h l b (phase m n l b s) (i+d.1) (j+d.2)
  have hh : 3 ≤ ∑ d ∈ near2, if f d then power 3 0 d else 0 :=
    valid h l b (all_corners h l b) _ i j (inside _ _ _ hp.1).1 (inside _ _ _ hp.2).1
  let D := near2.filter (fun d => f d)
  have hu : D.image (offset p l b) ⊆ towers m n h s := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
    obtain ⟨he,hf⟩ := mem_filter.mp hd
    have hx := near_bounds _ he
    have hi : i ≤ (m:ℤ)-9 := away _ hm _
    have hj : j ≤ (n:ℤ)-9 := away _ hn _
    have hl : inward m l (offset p l b d).1 = i+d.1 := shift _ _ _ _
    have hb : inward n b (offset p l b d).2 = j+d.2 := shift _ _ _ _
    have hx' : inward m l (offset p l b d).1 ≤ (m:ℤ)-7 := by omega
    have hy' : inward n b (offset p l b d).2 ≤ (n:ℤ)-7 := by omega
    have ha : 0 ≤ i+d.1 ∧ 0 ≤ j+d.2 := by
      by_contra! hh
      have : i+d.1<0 ∨ j+d.2<0 := by omega
      simp only [f,core,if_pos this] at hf
      cases hf
    refine mem_filter.mpr ⟨mem_ground.mpr ⟨valid_coord _ _ _ (by omega) hx',
      valid_coord _ _ _ (by omega) hy'⟩,?_⟩
    rw [local_patch hm hn hx' hy',patch,hl,hb]
    exact hf
  refine hh.trans (le_trans ?_ (sum_le_sum_of_subset (f:=power 3 p) hu))
  rw [sum_image (offset_injective p l b).injOn]
  simp only [offset_power,D,sum_filter,le_refl]

end Broadcast.Board.Rim
end
