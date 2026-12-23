import Broadcast.Symmetry
/-! A shortest vector extends to a basis: a direct unimodular
calculation using the integer Bézout identity. -/
noncomputable section
namespace Broadcast.Plane
variable {A B U V : Pt} {a b c d : ℤ}

def vec (U V : Pt) (a b : ℤ) : Pt := (U.1*a + V.1*b, U.2*a + V.2*b)

theorem mem_vec {x : Pt} : x ∈ lattice U V ↔ ∃ a b : ℤ, vec U V a b = x := mem_lattice

theorem vec_mem (U V : Pt) (a b : ℤ) : vec U V a b ∈ lattice U V :=
  mem_vec.mpr ⟨a,b,rfl⟩

theorem size_vec (U V : Pt) (n : ℕ) (i j : ℤ) :
    size (vec U V (n*i) (n*j)) = n*size (vec U V i j) := by
  have hz : vec U V (n*i) (n*j) = ((n:ℝ)*(vec U V i j).1,(n:ℝ)*(vec U V i j).2) := by
    ext <;> simp [vec] <;> ring
  rw [hz]; simp [size,abs_mul,mul_max_of_nonneg _ _ (Nat.cast_nonneg n)]

theorem primitive_vec (h : Shortest (lattice U V) (vec U V a b)) : a.gcd b = 1 := by
  let n := a.gcd b
  have hp : 0 < n := Nat.pos_of_ne_zero fun he => h.2.1 (by
    obtain ⟨ha,hb⟩ := Int.gcd_eq_zero_iff.mp he
    simp [vec,ha,hb])
  obtain ⟨i,hi⟩ := Int.gcd_dvd_left a b
  obtain ⟨j,hj⟩ := Int.gcd_dvd_right a b
  change a = n*i at hi
  change b = n*j at hj
  have he : size (vec U V a b) = n*size (vec U V i j) := by
    rw [hi,hj]; exact size_vec _ _ _ _ _
  have hu := size_pos h.2.1
  have hv : vec U V i j ≠ 0 := by
    intro hz
    rw [he,hz] at hu
    simp [size] at hu
  have hw := h.2.2 _ (vec_mem U V i j) hv
  rw [he] at hw
  have hl : (n:ℝ) ≤ 1 :=
    (mul_le_mul_iff_left₀ (size_pos hv)).mp (hw.trans_eq (one_mul _).symm)
  have hl' : n ≤ 1 := by exact_mod_cast hl
  exact le_antisymm hl' hp

theorem compose_vec (U V : Pt) (a b c d i j : ℤ) :
    vec (vec U V a b) (vec U V c d) i j = vec U V (a*i+c*j) (b*i+d*j) := by
  ext <;> simp [vec] <;> ring

theorem unimodular (U V : Pt) (he : a*d-b*c=1) :
    lattice (vec U V a b) (vec U V c d) = lattice U V ∧
    det (vec U V a b) (vec U V c d) = det U V := by
  constructor
  · ext x
    rw [mem_vec,mem_vec]
    constructor
    · rintro ⟨i,j,rfl⟩
      exact ⟨_,_,(compose_vec ..).symm⟩
    · rintro ⟨i,j,rfl⟩
      refine ⟨d*i-c*j,a*j-b*i,?_⟩
      rw [compose_vec]
      congr 1
      · linear_combination i*he
      · linear_combination j*he
  · have h : (a:ℝ)*d-b*c=1 := by exact_mod_cast he
    unfold det vec
    dsimp only
    linear_combination (U.1*V.2-V.1*U.2)*h

theorem extend_basis (h : Shortest (lattice U V) A) :
    ∃ B, lattice A B = lattice U V ∧ det A B = det U V := by
  obtain ⟨a,b,rfl⟩ := mem_vec.mp h.1
  have hg := primitive_vec h
  have hu := Int.gcd_eq_gcd_ab a b
  rw [hg] at hu
  exact ⟨vec U V (-(a.gcdB b)) (a.gcdA b),unimodular U V (by simpa using hu.symm)⟩

theorem flip_basis (A B : Pt) : lattice A (-B) = lattice A B ∧ det A (-B) = -det A B := by
  constructor
  · ext x
    rw [mem_vec,mem_vec]
    constructor <;> rintro ⟨i,j,rfl⟩ <;> exact ⟨i,-j,by simp [vec]⟩
  · simp [det]; ring

theorem adjust_basis (A B : Pt) (i : ℤ) :
    lattice A (vec A B i 1) = lattice A B ∧ det A (vec A B i 1) = det A B := by
  have he := unimodular A B (a:=1) (b:=0) (c:=i) (d:=1) (by ring)
  rwa [show vec A B 1 0 = A by simp [vec]] at he

theorem orient_basis (hd : det U V ≠ 0) (h : Shortest (lattice U V) A) :
    ∃ B, lattice A B = lattice U V ∧ det A B = |det U V| := by
  obtain ⟨B,hb,he⟩ := extend_basis h
  rcases lt_or_gt_of_ne hd with hn|hp
  · exact ⟨-B,(flip_basis A B).1.trans hb,by rw [(flip_basis A B).2,he,abs_of_neg hn]⟩
  · exact ⟨B,hb,by rwa [abs_of_pos hp]⟩

end Broadcast.Plane
end
