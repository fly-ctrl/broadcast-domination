import Broadcast.CornerNet
import Broadcast.Single
/-! The propagated lattice leaves no space for an additional point.
Classification up to signed coordinate permutations and translation. -/
open Broadcast.Long
noncomputable section
namespace Broadcast.Plane
namespace CornerNet
variable {T : Set Pt} {D r F d a b : ℝ} {p : Pt}

theorem close_integer (x : ℝ) : ∃ i : ℤ, |x-i| ≤ 1/2 := by
  refine ⟨⌊x+1/2⌋,abs_le.mpr ?_⟩
  constructor <;> linarith only [Int.floor_le (x+1/2),Int.lt_floor_add_one (x+1/2)]

theorem short_coeff {x y u v : ℝ} (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2)
    (hv : |u|+|v| ≤ D+r) : |u*x+v*y| ≤ (D+r)/2 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [hv,mul_le_mul_of_nonneg_left hx (abs_nonneg u),
    mul_le_mul_of_nonneg_left hy (abs_nonneg v)]

theorem rounded (hw : Widths r F a b) (hd : 0 < D) (hf : 0 < F) (q : Pt) :
    ∃ x ∈ shift p (lattice (D,b) (-a,D)), boxDist q x ≤ (D+r)/2 := by
  have hn : det (D,b) (-a,D) ≠ 0 := by
    simp only [det]
    linarith only [sq_nonneg D,hw.prod,hf]
  obtain ⟨u,hu⟩ := (mat_bij hn).2 (q-p)
  obtain ⟨i,hi⟩ := close_integer u.1
  obtain ⟨j,hj⟩ := close_integer u.2
  refine ⟨_,⟨_,⟨(i,j),rfl⟩,rfl⟩,?_⟩
  change boxDist q (p+mat (D,b) (-a,D) (embed (i,j))) ≤ _
  rw [boxDist,max_le_iff]
  rw [mat_apply] at hu ⊢
  obtain ⟨hu₁,hu₂⟩ := Prod.mk.inj hu
  simp only [embed,Prod.fst_add,Prod.snd_add]
  constructor
  · convert short_coeff (D:=D) (r:=r) (u:=D) (v:=-a) hi hj
      (by rw [abs_of_pos hd,abs_neg]; exact add_le_add le_rfl hw.left) using 2
    congr 1; dsimp at *; linarith only [hu₁]
  · convert short_coeff (D:=D) (r:=r) (u:=b) (v:=D) hi hj
      (by rw [abs_of_pos hd,add_comm]; exact add_le_add le_rfl hw.right) using 2
    congr 1; dsimp at *; linarith only [hu₂]

theorem rigid (h : CornerNet T D r F d) (hp : p ∈ T) (hw : Widths r F a b) {i j : Bool}
    (he : Incident T p D a b i j) : T = shift p (lattice (D,b) (-a,D)) := by
  have hu := h.contains hw (h.around hp hw he)
  refine Set.Subset.antisymm ?_ hu
  intro q hq
  obtain ⟨x,hx,hb⟩ := rounded (p:=p) hw h.dp h.fp q
  have hh : q=x := by
    by_contra hn
    linarith only [hb,h.apart _ hq _ (hu hx) hn,h.margin]
  rwa [hh]

theorem mirror (a b D : ℝ) (s : Bool) :
    ∃ m : Motion, lattice (D,orient s b) (-orient s a,D) = m.act '' lattice (D,b) (-a,D) := by
  cases s
  · exact ⟨.ident,by rw [Motion.lattice_eq]; rfl⟩
  · refine ⟨⟨false,false,true⟩,?_⟩
    rw [Motion.lattice_eq]
    change lattice (D,-b) (- -a,D)= lattice (D,-b) (-a,-D)
    ext p
    simp only [mem_lattice]
    constructor <;> rintro ⟨i,j,rfl⟩ <;> refine ⟨i,-j,?_⟩ <;> ext <;> push_cast <;> ring

theorem to_orbit {U : Set Pt} (hh : uv '' U = shift (uv p) T) {L : Set Pt}
    (hm : ∃ m : Motion, T = m.act '' L) : Orbit U L := by
  obtain ⟨m,hm⟩ := hm
  refine ⟨p,m,?_⟩
  rw [← hm]
  apply Set.image_injective.mpr uv_inj
  rw [hh]
  simp only [shift,Set.image_image,map_add,uv_xy]

end CornerNet
end Broadcast.Plane
end
