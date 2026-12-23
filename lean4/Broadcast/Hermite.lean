import Broadcast.Standard
/-! §32. Column Hermite form in the original grid. Given two arbitrary
integer generators, extract the canonical parameters by Bézout and
reduction modulo the horizontal period. -/
namespace Broadcast.Grid.Hermite

structure Code where
  a : ℤ
  b : ℤ
  g : ℤ
deriving DecidableEq

def Good (h : Code) := 0<h.a ∧ 0<h.g ∧ 0≤h.b ∧ h.b<h.a
def basis (h : Code) := coset 0 (h.a,0) (h.b,h.g)

def encode (u v : Pt) : Code :=
  let g := (Int.gcd u.2 v.2:ℤ)
  let a := |u.1*(v.2/g)-v.1*(u.2/g)|
  let b := u.1*Int.gcdA u.2 v.2+v.1*Int.gcdB u.2 v.2
  ⟨a,b%a,g⟩

variable {h k : Code} {u v : Pt} {a b g i j s t : ℤ}

theorem mem_iff {p : Pt} :
    p∈basis h ↔ ∃ m n : ℤ, p.1=m*h.a+n*h.b ∧ p.2=n*h.g := by
  simp only [basis,mem_coset,zero_add,Prod.ext_iff,Prod.fst_add,Prod.snd_add,
    zsmul_eq_mul]
  simp [eq_comm]

theorem reduce (a b g : ℤ) : basis ⟨|a|,b%|a|,g⟩=basis ⟨a,b,g⟩ := by
  have aux : basis ⟨|a|,b%|a|,g⟩=basis ⟨|a|,b,g⟩ := by
    ext p
    rw [mem_iff,mem_iff]
    dsimp only
    constructor
    · rintro ⟨i,j,hx,hy⟩
      exact ⟨i-j*(b/|a|),j,by linear_combination hx + j * Int.emod_add_mul_ediv b |a|,hy⟩
    · rintro ⟨i,j,hx,hy⟩
      exact ⟨i+j*(b/|a|),j,by linear_combination hx - j * Int.emod_add_mul_ediv b |a|,hy⟩
  rw [aux]
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha]
  rw [abs_of_nonpos ha]
  ext p
  rw [mem_iff,mem_iff]
  dsimp only
  constructor <;> rintro ⟨i,j,hx,hy⟩ <;> exact ⟨-i,j,by rw [hx];ring,hy⟩

theorem transform (u v : Pt) (hu : u.2=g*s) (hv : v.2=g*t) (hb : s*i+t*j=1) :
    coset 0 u v = basis ⟨u.1*t-v.1*s,u.1*i+v.1*j,g⟩ := by
  ext p
  rw [mem_iff]
  dsimp only
  constructor
  · rintro ⟨l,m,rfl⟩
    refine ⟨l*j-m*i,l*s+m*t,?_,?_⟩
    · simp [zsmul_eq_mul]
      linear_combination -(l*u.1+m*v.1)*hb
    · simp [zsmul_eq_mul,hu,hv]; ring
  · rintro ⟨l,m,hx,hy⟩
    refine ⟨l*t+m*i,m*j-l*s,?_⟩
    ext <;> simp [zsmul_eq_mul,hu,hv,hx,hy]
    · ring
    · linear_combination m*g*hb

theorem encode_spec (hd : det u v≠0) :
    Good (encode u v) ∧ coset 0 u v = basis (encode u v) ∧
      (encode u v).a*(encode u v).g=|det u v| := by
  let g := (Int.gcd u.2 v.2:ℤ)
  let s := u.2/g
  let t := v.2/g
  let i := Int.gcdA u.2 v.2
  let j := Int.gcdB u.2 v.2
  let a := u.1*t-v.1*s
  let b := u.1*i+v.1*j
  have hu : g*s=u.2 := Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)
  have hv : g*t=v.2 := Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)
  have he : a*g=det u v := by
    change (u.1*t-v.1*s)*g = u.1*v.2-u.2*v.1
    rw [←hu,←hv];ring
  have ha : 0 < |a| := abs_pos.mpr (left_ne_zero_of_mul (he.symm ▸ hd : a*g≠0))
  have hg : 0<g := by
    have hn : g≠0 := right_ne_zero_of_mul (he.symm ▸ hd : a*g≠0)
    unfold g at *;omega
  have hb : s*i+t*j=1 := by
    apply mul_left_cancel₀ hg.ne'
    rw [mul_add,←mul_assoc,←mul_assoc,hu,hv,mul_one]
    exact (Int.gcd_eq_gcd_ab _ _).symm
  change Good ⟨|a|,b%|a|,g⟩ ∧ coset 0 u v=basis ⟨|a|,b%|a|,g⟩ ∧ |a| * g = |det u v|
  refine ⟨⟨ha,hg,Int.emod_nonneg b ha.ne',Int.emod_lt_of_pos b ha⟩,?_,?_⟩
  · rw [reduce]
    exact transform u v hu.symm hv.symm hb
  rw [←he,abs_mul,abs_of_pos hg]

theorem axis (hg : 0<h.g) (x : ℤ) : (x,0)∈basis h ↔ h.a∣x := by
  rw [mem_iff]
  constructor
  · rintro ⟨m,n,hx,hy⟩
    have hn : n=0 := (mul_eq_zero.mp (show n*h.g=0 from hy.symm)).resolve_right hg.ne'
    exact ⟨m,by simpa [hn,mul_comm] using hx⟩
  rintro ⟨m,rfl⟩
  exact ⟨m,0,by simp [mul_comm],by simp⟩

theorem generators (h : Code) : (h.a,0)∈basis h ∧ (h.b,h.g)∈basis h :=
  ⟨mem_iff.mpr ⟨1,0,by simp,by simp⟩,mem_iff.mpr ⟨0,1,by simp,by simp⟩⟩

theorem nested (hh : Good h) (hk : Good k) (hx : basis h ⊆ basis k) :
    k.a ≤ h.a ∧ k.g ≤ h.g := by
  refine ⟨Int.le_of_dvd hh.1 ((axis hk.2.1 _).mp (hx (generators _).1)),?_⟩
  obtain ⟨m,n,_,he⟩ := mem_iff.mp (hx (generators _).2)
  exact Int.le_of_dvd hh.2.1 ⟨n,he.trans (mul_comm ..)⟩

theorem unique (hh : Good h) (hk : Good k) (hx : basis h = basis k) : h=k := by
  obtain ⟨ha,hg⟩ := nested hh hk hx.subset
  obtain ⟨ha',hg'⟩ := nested hk hh hx.symm.subset
  have he := hg'.antisymm hg
  have hf := ha'.antisymm ha
  obtain ⟨m,n,hb,hn⟩ := mem_iff.mp (hx.subset (generators h).2)
  have eq : n=1 := mul_right_cancel₀ hk.2.1.ne' (by rw [←hn,one_mul];exact he)
  have bm : h.b%h.a=k.b%k.a := by
    dsimp at hb
    rw [eq,one_mul,add_comm] at hb
    rw [hf,hb,Int.add_mul_emod_self_right]
  rw [Int.emod_eq_of_lt hh.2.2.1 hh.2.2.2,Int.emod_eq_of_lt hk.2.2.1 hk.2.2.2] at bm
  cases h;cases k
  rw [Code.mk.injEq]
  exact ⟨hf,bm,he⟩

theorem canonical (hd : det u v ≠ 0) :
    ∃! h, Good h ∧ coset 0 u v=basis h := by
  obtain ⟨hh,he,_⟩ := encode_spec hd
  exact ⟨_,⟨hh,he⟩,fun k hk => unique hk.1 hh (hk.2.symm.trans he)⟩

theorem determinant (hh : Good h) : det (h.a,0) (h.b,h.g)=h.a*h.g ∧ 0<h.a*h.g :=
  ⟨by simp [det],mul_pos hh.1 hh.2.1⟩

theorem standard (hh : Good h) : Standard (basis h) ↔ h.g=1 := by
  have hd := determinant hh
  rw [basis,standard_iff (by rw [hd.1];exact hd.2.ne')]
  change Int.gcd 0 h.g=1 ↔ _
  rw [Int.gcd_zero_left]
  have := hh.2.1
  omega

theorem fraction (hh : Good h) :
    density (basis h) = 1/((h.a:ℝ)*h.g) := by
  have hd := determinant hh
  rw [basis,coset_density (by rw [hd.1];exact hd.2.ne'), hd.1,
    abs_of_pos (by exact_mod_cast hd.2),Int.cast_mul]

end Broadcast.Grid.Hermite
