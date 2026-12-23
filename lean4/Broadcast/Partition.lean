import Broadcast.Tiling
/-! Section 3, geometric partition before testing the signal.
A half-open convention makes assignment unique and deletes zero-area
gaps. The corresponding closed tiles cover with disjoint interiors. -/
noncomputable section
namespace Broadcast.Plane.Gap
open Set
variable {t r D a b : ℝ} {p q x : Pt} {u v : Bool}

def cell (J : ℝ → ℝ → Set ℝ) (D a b : ℝ) (p : Pt) (gap : Bool) : Set Pt :=
  if gap then J (p.1+D/2-a) (p.1+D/2) ×ˢ J (p.2+D/2) (p.2+D/2+b)
  else J (p.1-D/2) (p.1+D/2) ×ˢ J (p.2-D/2) (p.2+D/2)

theorem partition_exists (h : Good t r D a b) (x : Pt) :
    ∃ p∈towers D a b, ∃ k, x∈cell Ico D a b p k := by
  obtain ⟨p,hp,f,hf,hw⟩ := decomposition (det_pos h).ne' (x+(D/2,D/2))
  have h₁ := congrArg Prod.fst hw
  have h₂ := congrArg Prod.snd hw
  simp only [mat_apply,Prod.fst_add,Prod.snd_add] at h₁ h₂
  have ha := h.ha
  have hb := h.hb
  have hd := h.pos
  have ha' : a ≤ D := by linarith [h.hD,h.ht,h.hab]
  have hb' : b ≤ D := by linarith [h.hD,h.ht,h.hab]
  obtain ⟨⟨f₁,f₂⟩,⟨f₃,f₄⟩⟩ := hf
  have hx : p.1-D/2-a ≤ x.1 ∧ x.1 < p.1+D/2 := by constructor <;> nlinarith
  have hy : p.2-D/2 ≤ x.2 ∧ x.2 < p.2+D/2+b := by constructor <;> nlinarith
  rcases lt_or_ge x.2 (p.2+D/2) with hh|hh
  · rcases lt_or_ge x.1 (p.1-D/2) with hv|hv
    · have hm := lattice_add hp (lattice_neg (lattice_A _ _))
      rcases lt_or_ge x.2 (p.2-b+D/2) with hs|hs
      · refine ⟨_,hm,false,?_⟩
        simp only [cell,Bool.false_eq_true,↓reduceIte,mem_prod,mem_Ico,
          Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg]
        exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
      · refine ⟨_,hm,true,?_⟩
        simp only [cell,↓reduceIte,mem_prod,mem_Ico,
          Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg]
        exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    exact ⟨_,hp,false,⟨hv,hx.2⟩,⟨hy.1,hh⟩⟩
  · rcases lt_or_ge x.1 (p.1+D/2-a) with hv|hv
    · refine ⟨_,lattice_add hp (lattice_B _ _),false,?_⟩
      simp only [cell,Bool.false_eq_true,↓reduceIte,mem_prod,mem_Ico,
        Prod.fst_add,Prod.snd_add]
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    exact ⟨_,hp,true,⟨hv,hx.2⟩,⟨hh,hy.2⟩⟩

theorem displacement (hp : p∈towers D a b) (hq : q∈towers D a b) :
    ∃ i j : ℤ, D*i-a*j=p.1-q.1 ∧ b*i+D*j=p.2-q.2 := by
  obtain ⟨i,j,he⟩ := mem_lattice.mp (lattice_add hp (lattice_neg hq))
  simp [Prod.ext_iff] at he
  exact ⟨i,j,by linarith,by linarith⟩


theorem separate (h : Good t r D a b) (hp : p∈towers D a b) (hq : q∈towers D a b)
    (hx : |p.1-q.1|<D) (hy : |p.2-q.2|<D) : p=q := by
  obtain ⟨i,j,h₁,h₂⟩ := displacement hp hq
  rw [abs_lt] at hx hy
  have ha := h.ha
  have hb := h.hb
  have hd := h.pos
  have hs (z : ℤ) : (z:ℝ) ≤ -1 ∨ (z:ℝ)=0 ∨ 1≤(z:ℝ) := by norm_cast;omega
  rcases hs i with hi|hi|hi <;> rcases hs j with hj|hj|hj
  all_goals
    try nlinarith
  rw [hi,hj] at h₁ h₂
  exact Prod.ext (by linarith) (by linarith)

theorem mixed (h : Good t r D a b) (hp : p∈towers D a b) (hq : q∈towers D a b)
    (hx : x∈cell Ico D a b p false) (hy : x∈cell Ico D a b q true) : False := by
  obtain ⟨i,j,h₁,h₂⟩ := displacement hp hq
  simp [cell] at hx hy
  have ha := h.ha
  have hb := h.hb
  have hd := h.pos
  have hs (z : ℤ) : (z:ℝ)≤0 ∨ 1≤(z:ℝ) := by norm_cast;omega
  rcases hs i with hi|hi <;> rcases hs j with hj|hj <;> nlinarith


theorem partition_unique (h : Good t r D a b) (hp : p∈towers D a b) (hq : q∈towers D a b)
    (hx : x∈cell Ico D a b p u) (hy : x∈cell Ico D a b q v) : p=q ∧ u=v := by
  have ha : a ≤ D := by linarith [h.hD,h.ht,h.hab,h.hb]
  have hb : b ≤ D := by linarith [h.hD,h.ht,h.hab,h.ha]
  cases u <;> cases v
  · simp [cell] at hx hy
    exact ⟨separate h hp hq (by rw [abs_lt];constructor <;> linarith)
      (by rw [abs_lt];constructor <;> linarith),rfl⟩
  · exact (mixed h hp hq hx hy).elim
  · exact (mixed h hq hp hy hx).elim
  · simp [cell] at hx hy
    exact ⟨separate h hp hq (by rw [abs_lt];constructor <;> linarith)
      (by rw [abs_lt];constructor <;> linarith),rfl⟩

theorem closed_tiles (h : Good t r D a b) (x : Pt) :
    (∃ p∈towers D a b, ∃ k, x∈cell Icc D a b p k ∧ (k=true → 0<a ∧ 0<b)) ∧
    (∀ p∈towers D a b, ∀ q∈towers D a b, ∀ u v, x∈interior (cell Icc D a b p u) →
      x∈interior (cell Icc D a b q v) → p=q ∧ u=v) := by
  constructor
  · obtain ⟨p,hp,k,hx⟩ := partition_exists h x
    refine ⟨p,hp,k,?_,?_⟩
    · cases k <;> simp only [cell,Bool.false_eq_true,↓reduceIte,mem_prod,mem_Icc,mem_Ico] at hx ⊢ <;>
        exact ⟨⟨hx.1.1,hx.1.2.le⟩,hx.2.1,hx.2.2.le⟩
    · rintro rfl
      simp [cell] at hx
      constructor <;> linarith
  · have hi (q : Pt) (k : Bool) : interior (cell Icc D a b q k) ⊆ cell Ico D a b q k := by
      cases k <;> simp only [cell,Bool.false_eq_true,↓reduceIte,interior_prod_eq,interior_Icc] <;>
        exact Set.prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self
    exact fun p hp q hq u v hx hy => partition_unique h hp hq (hi p u hx) (hi q v hy)

end Broadcast.Plane.Gap
end
