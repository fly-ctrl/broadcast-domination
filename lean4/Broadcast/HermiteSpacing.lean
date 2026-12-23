import Broadcast.HermiteTest
/-! The exact spacing filter of §32, including the row zero vector
and the fact that no unexamined distant row can decrease the minimum. -/
namespace Broadcast.Grid.Hermite
variable {h : Code} {a j : ℤ}

def gap (a x : ℤ) := min (x%a) (a-x%a)
def row (h : Code) (j : ℤ) := j*h.g+gap h.a (j*h.b)

theorem residue_abs (ha : 0<a) (x : ℤ) :
    IsLeast {d | ∃ m : ℤ, d=|m*a+x|} (gap a x) := by
  have h₁ := Int.emod_nonneg x ha.ne'
  have h₂ := Int.emod_lt_of_pos x ha
  have hh := Int.emod_add_mul_ediv x a
  constructor
  · unfold gap
    rcases le_total (x%a) (a-x%a) with he|he
    · rw [min_eq_left he]
      exact ⟨-(x/a),by rw [show -(x/a)*a+x=x%a by linarith,abs_of_nonneg h₁]⟩
    · rw [min_eq_right he]
      exact ⟨-(x/a)-1,by rw [show (-(x/a)-1)*a+x=x%a-a by linarith,
        abs_of_nonpos (by omega)];omega⟩
  rintro d ⟨m,rfl⟩
  have he : m*a+x=(m+x/a)*a+x%a := by linarith
  unfold gap
  rcases le_or_gt 0 (m+x/a) with hp|hp
  · have := mul_nonneg hp ha.le
    apply (min_le_left ..).trans
    exact le_trans (by omega : x%a≤m*a+x) (le_abs_self _)
  have he' := mul_le_mul_of_nonneg_right (show m+x/a≤ -1 by omega) ha.le
  rw [neg_one_mul] at he'
  apply (min_le_right ..).trans
  exact le_trans (by omega : a-x%a≤ -(m*a+x)) (neg_le_abs _)

theorem dist_formula (p : Pt) : (dist p 0:ℤ)=|p.1|+|p.2| := by
  simp [dist]

theorem row_bound (hh : Good h) (hj : 0<j) :
    IsLeast {d : ℤ | ∃ p∈basis h, p.2=j*h.g ∧ d=dist p 0} (row h j) := by
  have hp := mul_pos hj hh.2.1
  obtain ⟨⟨m,hm⟩,hb⟩ := residue_abs hh.1 (j*h.b)
  constructor
  · refine ⟨(m*h.a+j*h.b,j*h.g),mem_iff.mpr ⟨m,j,rfl,rfl⟩,rfl,?_⟩
    rw [row,hm,dist_formula]
    exact (add_comm ..).trans (by dsimp only; rw [abs_of_pos hp])
  rintro _ ⟨p,hs,hy,rfl⟩
  obtain ⟨i,k,hx,hk⟩ := mem_iff.mp hs
  obtain rfl : k=j := mul_right_cancel₀ hh.2.1.ne' (hk.symm.trans hy)
  rw [dist_formula,hy,abs_of_pos hp,add_comm]
  exact add_le_add_right (hb ⟨i,by rw [hx]⟩) _

theorem row_zero (hh : Good h) :
    IsLeast {d : ℤ | ∃ p∈basis h, p.2=0 ∧ p≠0 ∧ d=dist p 0} h.a := by
  constructor
  · refine ⟨_,(generators h).1,rfl,by simp [hh.1.ne'],?_⟩
    rw [dist_formula];simp [abs_of_pos hh.1]
  rintro _ ⟨⟨x,y⟩,hp,rfl : y=0,hp',rfl⟩
  have hx : x≠0 := fun he => hp' (by simp [he])
  rw [dist_formula]
  simp only [abs_zero,add_zero]
  have hdvd := (axis hh.2.1 _).mp hp
  apply Int.le_of_dvd (abs_pos.mpr hx)
  rcases le_total 0 x with hu|hu
  · rwa [abs_of_nonneg hu]
  rwa [abs_of_nonpos hu,dvd_neg]

theorem spacing (hh : Good h) (d : ℤ) :
    (∀ p∈basis h, p≠0 → d≤dist p 0) ↔
      d≤h.a ∧ ∀ j : ℤ, 0<j → j*h.g<h.a → d≤row h j := by
  constructor
  · intro hs
    obtain ⟨p,hp,_,hn,he⟩ := (row_zero hh).1
    refine ⟨he ▸ hs p hp hn,?_⟩
    intro j hj _
    obtain ⟨q,hq,hy,hv⟩ := (row_bound hh hj).1
    rw [hv]
    apply hs _ hq
    intro hq'
    have hx := mul_pos hj hh.2.1
    rw [←hy,hq'] at hx
    exact lt_irrefl _ hx
  rintro ⟨hd,hs⟩
  have aux (p : Pt) (hp : p∈basis h) (hn : p≠0) (hy : 0≤p.2) : d≤dist p 0 := by
    rcases hy.eq_or_lt with he|he
    · exact hd.trans ((row_zero hh).2 ⟨p,hp,he.symm,hn,rfl⟩)
    obtain ⟨m,j,_,hj⟩ := mem_iff.mp hp
    have hj' := pos_of_mul_pos_left (hj ▸ he : 0<j*h.g) hh.2.1.le
    rcases lt_or_ge (j*h.g) h.a with hc|hc
    · exact (hs j hj' hc).trans ((row_bound hh hj').2 ⟨p,hp,hj,rfl⟩)
    rw [dist_formula,abs_of_pos he,hj]
    exact (hd.trans hc).trans (le_add_of_nonneg_left (abs_nonneg _))
  intro p hp hn
  rcases le_total 0 p.2 with hy|hy
  · exact aux _ hp hn hy
  have hp' : -p∈basis h := by
    obtain ⟨i,j,hx,hy'⟩ := mem_iff.mp hp
    exact mem_iff.mpr ⟨-i,-j,by simp [hx];ring,by simp [hy']⟩
  simpa [dist_formula] using aux (-p) hp' (neg_ne_zero.mpr hn) (by simpa)

end Broadcast.Grid.Hermite
