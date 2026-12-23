import Broadcast.Gap

/-! §3. Constructive reduction of a parallelogram to the large square
and the small rectangle. The area calculation is independent of this cover. -/

open Filter
open scoped ENNReal
noncomputable section
namespace Broadcast.Plane.Gap

variable {t r D a b x y : ℝ}

theorem reduce (h : Good t r D a b) (hx : -a ≤ x ∧ x ≤ D)
    (hy : 0 ≤ y ∧ y ≤ D+b) :
    Served t r (towers D a b) (x-D/2,y-D/2) := by
  have ha := h.ha
  have hb := h.hb
  have ha' : a ≤ D := by linarith [h.hD,h.ht,h.hab]
  have hb' : b ≤ D := by linarith [h.hD,h.ht,h.hab]
  rcases le_total D y with htop|hbot
  · rcases le_total (D-a) x with hright|hleft
    · apply gap h <;> constructor <;> linarith
    have hs : Served t r (towers D a b) (x+a-D/2,y-D-D/2) :=
      core h (by rw [abs_le]; constructor <;> linarith)
        (by rw [abs_le]; constructor <;> linarith)
    rw [show (x-D/2,y-D/2) = ((-a,D):Pt) + (x+a-D/2,y-D-D/2) by ext <;> dsimp <;> ring]
    exact hs.shift (lattice_B _ _)
  rcases le_total 0 x with hright|hleft
  · apply core h <;> rw [abs_le] <;> constructor <;> linarith
  have hs : Served t r (towers D a b) (x+D-D/2,y+b-D/2) := by
    rcases le_total (y+b) D with hh|hh
    · apply core h <;> rw [abs_le] <;> constructor <;> linarith
    · apply gap h <;> constructor <;> linarith
  rw [show (x-D/2,y-D/2) = -((D,b):Pt) + (x+D-D/2,y+b-D/2) by ext <;> dsimp <;> ring]
  exact hs.shift (lattice_neg (lattice_A _ _))

theorem det_pos (h : Good t r D a b) : 0 < det (D,b) (-a,D) := by
  have hd := h.pos
  have ha := h.ha
  have hb := h.hb
  simp only [det, neg_mul, sub_neg_eq_add]
  positivity

theorem served (h : Good t r D a b) (w : Pt) : Served t r (towers D a b) w := by
  obtain ⟨p,hp,f,hf,hw⟩ := decomposition (det_pos h).ne' (w+(D/2,D/2))
  let z := mat (D,b) (-a,D) f
  have hx : -a ≤ z.1 ∧ z.1 ≤ D := by
    simp only [z,mat_apply]
    constructor <;> nlinarith [h.pos,h.ha,hf.1.1,hf.1.2,hf.2.1,hf.2.2]
  have hy : 0 ≤ z.2 ∧ z.2 ≤ D+b := by
    simp only [z,mat_apply]
    constructor <;> nlinarith [h.pos,h.hb,hf.1.1,hf.1.2,hf.2.1,hf.2.2]
  have he : w = p+(z.1-D/2,z.2-D/2) := by
    change p+z = w+(D/2,D/2) at hw
    rw [eq_sub_iff_add_eq.mpr hw.symm, add_sub_assoc]
    rfl
  rw [he]
  exact (reduce h hx hy).shift hp

abbrev pattern (D a b : ℝ) := lattice (xy (D,b)) (xy (-a,D))

theorem covers (h : Good t r D a b) : Covers t r (pattern D a b) :=
  covers_of_served (served h)

theorem determinant : det (xy (D,b)) (xy (-a,D)) = -(D^2+a*b)/2 := by
  rw [xy_det]
  dsimp [det]
  ring

theorem det_ne (h : Good t r D a b) : det (xy (D,b)) (xy (-a,D)) ≠ 0 := by
  rw [xy_det]
  exact div_ne_zero (neg_ne_zero.mpr (det_pos h).ne') (by norm_num)

theorem reciprocal (h : Good t r D a b) :
    1 / |det (xy (D,b)) (xy (-a,D))| = 2/(D^2+a*b) := by
  have hd := h.pos
  have ha := h.ha
  have hb := h.hb
  rw [determinant, abs_div, abs_neg, abs_of_pos (show 0 < D^2 + a*b by positivity),
    abs_of_pos (by norm_num : (0:ℝ) < 2), div_div_eq_mul_div]
  ring

theorem exact_density (h : Good t r D a b) :
    density (pattern D a b) = ENNReal.ofReal (2/(D^2 + a*b)) := by
  rw [pattern, lattice_density (det_ne h), reciprocal h]

theorem construction (h : Good t r D a b) :
    delta t r ≤ ENNReal.ofReal (2/(D^2 + a*b)) :=
  (delta_le (lattice_local (det_ne h)) (covers h)).trans_eq (exact_density h)

theorem plane_A (hr : 0 < r) (ht : r ≤ t) :
    delta t r ≤ ENNReal.ofReal (2/((2*t-r)^2 + r^2/4)) := by
  have h : Good t r (2*t-r) (r/2) (r/2) :=
    ⟨rfl,hr,ht,by linarith,by linarith,by linarith⟩
  rw [show r^2/4 = (r/2)*(r/2) by ring]
  exact construction h

end Broadcast.Plane.Gap
end
