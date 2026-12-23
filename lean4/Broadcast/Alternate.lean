import Broadcast.Patches
/-! Pass from one central test square to the whole plane, including
alternating classes. The central parallelogram has center D/2. -/
noncomputable section
namespace Broadcast.Plane.Motif
open Set
open scoped Classical
variable {t r R : ℝ} (M : Motif)

def base (i : Grid.Pt) := vec M.A M.B i.1 i.2

theorem base_eq (i : Grid.Pt) : M.base i = mat M.A M.B (embed i) := by
  rw [mat_apply]; rfl

theorem base_inj (hd : det M.A M.B ≠ 0) : Function.Injective M.base := by
  intro i j h
  rw [base_eq,base_eq] at h
  exact embed_injective ((mat_bij hd).1 h)

theorem base_add (i j : Grid.Pt) : M.base (i+j) = M.base i + M.base j := by
  ext <;> simp [base,vec] <;> ring

theorem base_sub (i j : Grid.Pt) : M.base (i-j) = M.base i - M.base j := by
  ext <;> simp [base,vec] <;> ring

theorem loc_eq (i : Grid.Pt) : M.loc i = M.base i + if oddIndex i then M.D else 0 := rfl

theorem even_shift (i : Grid.Pt) (hi : ¬ oddIndex i) {x : Pt} (h : Served t r M.towers x) :
    Served t r M.towers (M.base i + x) := by
  apply h.map (M.base i + ·) (fun _ _ e => add_left_cancel e)
  · rintro _ ⟨j,rfl⟩
    have hh : oddIndex (i+j) ↔ oddIndex j := by
      simp only [oddIndex,Prod.fst_add,Prod.snd_add] at *
      omega
    exact ⟨i+j,by rw [loc_eq,base_add,loc_eq,hh,add_assoc]⟩
  · intro p; simp [boxDist]

theorem odd_shift (i : Grid.Pt) (hi : oddIndex i) {x : Pt} (h : Served t r M.towers x) :
    Served t r M.towers (M.base i + M.D - x) := by
  apply h.map (M.base i + M.D - ·) (fun _ _ e => sub_right_inj.mp e)
  · rintro _ ⟨j,rfl⟩
    have hh : oddIndex (i-j) ↔ ¬oddIndex j := by
      simp only [oddIndex,Prod.fst_sub,Prod.snd_sub] at *
      omega
    refine ⟨i-j,?_⟩
    rw [loc_eq,base_sub,loc_eq]
    by_cases hg : oddIndex j
    · rw [if_pos hg, if_neg (mt hh.mp (not_not.mpr hg))]; abel
    · rw [if_neg hg,if_pos (hh.mpr hg)]; abel
  · intro p; simp [boxDist,abs_sub_comm]

theorem coord {U V a b : ℝ} (hh : |U|+|V| ≤ 2*R)
    (ha : a ∈ Ico (0:ℝ) 1) (hb : b ∈ Ico (0:ℝ) 1) :
    |U*a+V*b-(U+V)/2| ≤ R := by
  have hu : |a-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have hv : |b-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩
  rw [show U*a+V*b-(U+V)/2=U*(a-1/2)+V*(b-1/2) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  linarith only [hh,mul_le_mul_of_nonneg_left hu (abs_nonneg U),
    mul_le_mul_of_nonneg_left hv (abs_nonneg V)]

theorem all_points (hd : det M.A M.B ≠ 0) (hx : |M.A.1|+|M.B.1| ≤ 2*R)
    (hy : |M.A.2|+|M.B.2| ≤ 2*R) (hh : M.Filled t r R) (x : Pt) :
    Served t r M.towers x := by
  let c : Pt := ((M.A.1+M.B.1)/2-M.D.1/2,(M.A.2+M.B.2)/2-M.D.2/2)
  obtain ⟨_,⟨i,rfl⟩,f,hf,he⟩ := decomposition hd (x+c)
  change mat M.A M.B (embed i) + mat M.A M.B f = x+c at he
  rw [← M.base_eq,mat_apply] at he
  have h₁ := abs_le.mp (coord hx hf.1 hf.2)
  have h₂ := abs_le.mp (coord hy hf.1 hf.2)
  have e₁ := congrArg Prod.fst he
  have e₂ := congrArg Prod.snd he
  simp only [Prod.fst_add,Prod.snd_add,c] at e₁ e₂
  by_cases hi : oddIndex i
  · have hu : Served t r M.towers (M.base i + M.D - x) := by
      apply hh <;> simp only [Prod.fst_add,Prod.snd_add] <;> linarith
    simpa using M.odd_shift i hi hu
  · have hu : Served t r M.towers (x-M.base i) := by
      apply hh <;> linarith
    simpa using M.even_shift i hi hu

theorem single (A B : Pt) : (Motif.mk A B 0).loc = (fun i => mat A B (embed i)) := by
  ext1 i
  simp [loc_eq,base_eq]
theorem single_towers (A B : Pt) : (Motif.mk A B 0).towers = lattice A B := by
  rw [towers,single]; rfl
theorem single_inj {A B : Pt} (hd : det A B ≠ 0) :
    Function.Injective (Motif.mk A B 0).loc := by
  rw [single]; exact (mat_bij hd).1.comp embed_injective

end Broadcast.Plane.Motif
end
