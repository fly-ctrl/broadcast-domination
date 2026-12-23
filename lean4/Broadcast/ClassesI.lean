import Broadcast.Lead
/-! §29. A positive result only asserts attainment among single lattices. -/
noncomputable section
namespace Broadcast.Grid
open Index
variable {t r : ℕ}

def ClassResult (t r : ℕ) (ok : Prop) : Prop :=
  (ok → ∃ T, Standard T ∧ Covers t r T ∧ density T=deltaLat t r) ∧
  (¬ok → ∀ T, Standard T → Covers t r T → delta t r < density T)

theorem class_result (h : Range t r) (hl : H₁ t r < H₂ t r) (ht : 17 ≤ t) :
    ClassResult t r (Survives (C t r)) := by
  have hm : 16 < M t r := by have := h.cmin; unfold M; omega
  have hb : best t r = H₂ t r := max_eq_right hl.le
  have hd := exact_G h.lower h.hr h.ht
  rw [max_eq_right hl.le] at hd
  constructor
  · intro hs
    have hg := ((survives_iff hm).mp hs).2
    let j := d t r
    have ha : Second t r (P₂ t r j) (Q₂ t r j) (Z₂ t r j) (W₂ t r j) j :=
      ⟨rfl,rfl,rfl,rfl⟩
    have hh := ha.score.trans ((best_score t r j).2.mpr (near_d ..))
    rw [hd,← hh]
    exact realizer (second_parity ..) (by rw [hh,← hb]; exact h.positive)
      (ha.eligible_iff.mpr (.inr hg)) (cover₂ h hl.le (near_d ..))
  intro hn T hs hc
  by_cases hg : Class (C t r)
  · have he := exact_H h.lower h.hr h.ht
      (by rw [max_eq_right hl.le]; exact win₂ (by have := h.cmin; omega) hg)
      (by intro he; have := (Prod.mk.inj he).1; omega)
    obtain ⟨_,_,_,_,_,_,_,_,hh,_⟩ := he
    exact hh.trans_le (grid_lat_le hs.single hc)
  obtain ⟨U,_,hu,he⟩ := attain h
  refine lt_of_le_of_lt ((delta_le hu).trans he.le) (lt_of_lt_of_le ?_ (necessary_I h hs hc))
  apply div_lt_div_of_pos_left (by norm_num)
  · exact_mod_cast h.target_pos
  · rw [hb]; exact_mod_cast misses h hl ht hg hn

theorem classes_I (f : ℕ) :
    (excluded f).card = (if f%3=0 then 56 else 52) ∧
    ∀ t : ℕ, 100*(f+1) ≤ t → ClassResult t (t-f) (t%64 ∉ excluded f) := by
  refine ⟨excluded_card f,?_⟩
  intro t ht
  have hh : t%64 ∉ excluded f ↔ Survives (C t (t-f)) := by
    rw [difference t f (by omega)]
    simp [excluded,show t%64<64 by omega]
  rw [hh]
  exact class_result ⟨by omega,by omega,by omega⟩ (leads ht rfl) (by omega)

theorem diagonal_I (ht : 17 ≤ t) :
    ClassResult t t (t%64 ∈ ({4,14,18,24,40,46,50,60} : Finset ℕ)) := by
  have hh : Survives (C t t) ↔ t%64 ∈ ({4,14,18,24,40,46,50,60} : Finset ℕ) := by
    rw [← remaining]
    simpa [show t%64<64 by omega] using (difference t 0 (by omega))
  rw [← hh]
  exact class_result ⟨by omega,by omega,le_rfl⟩ (leads_diagonal ht) ht

theorem examples_I :
    (deltaStandard 8 8=1/39 ∧ deltaLat 8 8=1/40 ∧ delta 8 8 < deltaStandard 8 8) ∧
    (deltaStandard 9 9=1/49 ∧ deltaLat 9 9=1/49 ∧
      ∃ p q v, Split p q v ∧ Covers 9 9 (pair p q v) ∧ density (pair p q v)=1/50) := by
  obtain ⟨_,_,hc,hh⟩ := attain (show Range 8 8 from ⟨by decide,by decide,le_rfl⟩)
  obtain ⟨p,q,v,ha,_,hv,hd⟩ := Index.two (t:=9) (r:=9)
    ⟨by decide,by decide,le_rfl⟩ (by decide) (by decide)
  have h₈ := (delta_le hc).trans hh.le
  rw [exact_I (t:=8) (r:=8) (by decide) (by decide) le_rfl,exact_G (t:=8) (r:=8) (by decide) (by decide) le_rfl,
    exact_I (t:=9) (r:=9) (by decide) (by decide) le_rfl,exact_G (t:=9) (r:=9) (by decide) (by decide) le_rfl]
  rw [show target 8 8=78 by decide +kernel,show target 9 9=98 by decide +kernel,
    show max (H₁ 9 9) (H₂ 9 9)=98 by decide,show max (H₁ 8 8) (H₂ 8 8)=80 by decide]
  rw [show best 8 8=80 by decide] at h₈
  rw [show H₃ 9 9=100 by decide] at hd
  refine ⟨⟨by norm_num,by norm_num,h₈.trans_lt (by norm_num)⟩,by norm_num,by norm_num,
    p,q,v,ha,hv,hd.trans (by norm_num)⟩

end Broadcast.Grid
end
