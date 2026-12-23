import Broadcast.GridOrbit
import Broadcast.Sweep
/-! Theorem G, with both directions of the equality classification. -/
noncomputable section
namespace Broadcast.Grid
namespace Index
variable {t r : ℕ} {p q z w : ℤ} {T : Set Pt}

theorem Case.maximum (h : Case t r p q z w) (hh : best t r ≤ H p q z w) :
    Maximal t r p q z w := by
  rcases eq_or_lt_of_le h.hr with hr|hr
  · subst r
    rw [two_value h.toRange] at hh
    obtain ⟨hp,hw,he,_⟩ := h.optimal_two hh
    exact .inl ⟨rfl,hp,hw,he⟩
  refine .inr ⟨hr,?_⟩
  by_cases hl : 22 ≤ t ∨ (t:ℤ)<p
  · exact (h.forced hr hh hl).listed hh
  push Not at hl
  rcases (h.small hr hl.1 hl.2 ((cutoff_le t r).trans hh)).2 with he|he
  · exact he.listed hh
  · exact .inr (.inr he)

theorem Case.upper (h : Case t r p q z w) : H p q z w ≤ best t r := by
  rcases le_total (H p q z w) (best t r) with hb|hb
  · exact hb
  exact ((h.maximum hb).correct h.toRange h.toNormal).2.le

theorem universal (hr : Range t r) (hs : Single T) (hc : Covers t r T) :
    2/(best t r:ℝ) ≤ density T ∧ (density T ≤ 2/(best t r:ℝ) → Orbit t r T) := by
  obtain ⟨a,u,v,hd,rfl⟩ := hs
  obtain ⟨s,p,q,z,w,hn,he,hc',_,hy⟩ := normalize_cover hd hc
  have h : Case t r p q z w := ⟨hr,hn,hc'⟩
  have h₁ : (0:ℝ) < H p q z w := by exact_mod_cast hn.pos
  have h₂ : (0:ℝ) < best t r := by exact_mod_cast hr.positive
  rw [hy,div_le_div_iff₀ h₂ h₁,div_le_div_iff₀ h₁ h₂]
  constructor
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.upper) (by norm_num)
  · intro hh
    have hu : best t r ≤ H p q z w := by
      exact_mod_cast (le_of_mul_le_mul_left hh (by norm_num : (0:ℝ)<2))
    exact ⟨a,s.inv,p,q,z,w,hn,h.maximum hu,by rw [he,undoes]⟩

end Index
open Index
variable {t r : ℕ}

theorem exact_G (ht : 3 ≤ t) (hr : 2 ≤ r) (hrt : r ≤ t) :
    deltaLat t r = 2/(max (H₁ t r) (H₂ t r):ℤ) := by
  have h : Range t r := ⟨ht,hr,hrt⟩
  apply le_antisymm (upper_G h)
  obtain ⟨T,hs,hc,he⟩ := attain h
  apply le_csInf
  · exact ⟨_,T,hs,hc,he⟩
  rintro _ ⟨U,hu,hv,rfl⟩
  exact (universal h hu hv).1

theorem classify_G (ht : 3 ≤ t) (hr : 2 ≤ r) (hrt : r ≤ t) (T : Set Pt) :
    Single T ∧ Covers t r T ∧ density T = deltaLat t r ↔ Orbit t r T := by
  have h : Range t r := ⟨ht,hr,hrt⟩
  rw [exact_G ht hr hrt]
  exact ⟨fun ⟨hs,hc,he⟩ => (universal h hs hc).2 he.le,fun he => he.suffices h⟩

theorem separation_G (ht : 64 ≤ t) (hr : 2 ≤ r) (hrt : r ≤ t)
    {a u v : Pt} (hd : det u v ≠ 0) (hc : Covers t r (coset a u v))
    (hu : (D t r)^2 < 2*|det u v|) (hl : 16*best t r ≤ 16*(2*|det u v|)+t) :
    ∃ (s : Plane.Motion) (p q z w : ℤ), Normal p q z w ∧
      H p q z w = 2*|det u v| ∧ Families t r p q z w ∧
      coset a u v = move a s (form p q z w) := by
  obtain ⟨s,p,q,z,w,hn,he,hc',hh,_⟩ := normalize_cover hd hc
  have h : Case t r p q z w := ⟨⟨by omega,hr,hrt⟩,hn,hc'⟩
  exact ⟨s.inv,p,q,z,w,hn,hh,h.separation ht (by rwa [hh]) (by rwa [hh]),by rw [he,undoes]⟩

end Broadcast.Grid
end
