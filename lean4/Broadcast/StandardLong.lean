import Broadcast.GridClassA
import Broadcast.FirstI
/-! Section 16. Characterize existence of a standard *unrestricted*
optimum, using actual projections in the original coordinates. -/
noncomputable section
namespace Broadcast.Grid
open Index
variable {t r : ℕ} {a b c d : ℤ} {p u v : Pt} {T : Set Pt}

def StandardOpt (t r : ℕ) := ∃ T, Standard T ∧ Covers t r T ∧ density T=delta t r

theorem Standard.periodic (hs : Standard T) : DoublyPeriodic T := by
  obtain ⟨q,U,V,hd,rfl⟩ := hs.single
  exact coset_periodic hd

theorem Standard.projection (hs : Standard (coset p u v)) : Int.gcd u.2 v.2=1 := by
  obtain ⟨l,h,_,he⟩ := hs
  have h₀ : (0:Pt)∈coset p u v := by rw [he,congruence];simp
  have h₁ : (h,1)∈coset p u v := by rw [he,congruence];simp
  obtain ⟨i,j,hij⟩ := h₀
  obtain ⟨m,n,hmn⟩ := h₁
  rw [← Int.isCoprime_iff_gcd_eq_one]
  refine ⟨m-i,n-j,?_⟩
  have hx := congrArg Prod.snd hij
  have hy := congrArg Prod.snd hmn
  simp [zsmul_eq_mul] at hx hy
  linear_combination hy-hx

theorem Standard.either {s : Plane.Motion} (hs : Standard (move p s (coset 0 u v))) :
    Int.gcd u.2 v.2=1 ∨ Int.gcd u.1 v.1=1 := by
  rw [moved] at hs
  have hh := hs.projection
  rcases s with ⟨_|_,_,_|_⟩ <;> simp [motion,intFlip] at hh <;> tauto

theorem AChoice.first (h : AChoice r (D t r) a b) : First t r (D t r) b a (D t r) := by
  obtain ⟨ha,hb,hs,hp,hq,_⟩ := h
  unfold D at hp hq
  exact ⟨rfl,rfl,hb.le,ha.le,by omega,by omega,by omega⟩

theorem AChoice.full (h : AChoice r (D t r) a b) (hr : 4≤r) : a+b=2*half r := by
  have hh := h.first.widths (by omega) ((mul_comm _ _).trans h.prod)
  omega

theorem AChoice.same (h : AChoice r (D t r) a b) (hr : 4≤r)
    (g : AChoice r (D t r) c d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have hs := (h.full hr).trans (g.full hr).symm
  have hp := h.prod.trans g.prod.symm
  have he : (a-c)*(a-d)=0 := by linear_combination a*hs-hp
  rcases mul_eq_zero.mp he with he|he <;> omega

theorem AChoice.projections (h : AChoice r (D t r) a b) (hr : 4≤r) :
    Eligible (D t r) b a (D t r) ↔
      Int.gcd ((D t r-b)/2) ((a+b)/2)=1 ∨ Int.gcd ((D t r+b)/2) ((a+b)/2)=1 := by
  have hs := h.full hr
  have hb := h.pb
  rw [h.first.criterion (b:=half r) (by omega),show (a+b)/2=half r by omega,
    show (D t r+b)/2=(D t r-a)/2+1*half r by omega,gcd_slip]

theorem AChoice.exists_pair (t : ℕ) (hr : 4≤r) : ∃ a b, AChoice r (D t r) a b := by
  obtain ⟨x,y,hs,hp,hq,he⟩ := F_widths (show 2≤r by omega)
  have hu : 0<F r := by
    have hh : 2≤r/2 := by omega
    have : 4≤(r/2)^2 := by nlinarith
    unfold F; dsimp;split <;> omega
  rw [← he] at hu
  have hx : 0<x := Nat.pos_of_mul_pos_right hu
  have hy : 0<y := Nat.pos_of_mul_pos_left hu
  exact ⟨x,y,by omega,by omega,by omega,by unfold D;omega,by unfold D;omega,by exact_mod_cast he⟩

theorem long_standard (hr : 4≤r) (hd : 80*r ≤ 2*t-r) (h : AChoice r (D t r) a b) :
    StandardOpt t r ↔
      Int.gcd ((D t r-b)/2) ((a+b)/2)=1 ∨ Int.gcd ((D t r+b)/2) ((a+b)/2)=1 := by
  rw [←h.projections hr]
  have hz : Parity (D t r) b a (D t r) := ⟨h.pb.symm,h.pa⟩
  constructor
  · rintro ⟨T,hs,hc,he⟩
    obtain ⟨p,s,c,d,hg,rfl⟩ := (classify_A hr hd T).mp ⟨hs.periodic,hc,he⟩
    have hq : Eligible (D t r) d c (D t r) :=
      (eligible_iff ⟨hg.pb.symm,hg.pa⟩).mpr hs.either
    rcases h.same hr hg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hq
    rw [hg.first.criterion (b:=half r) (by have := hg.full hr;omega)] at hq
    rw [h.first.criterion (b:=half r) (by have := h.full hr;omega)]
    exact hq.symm
  · intro hel
    have hu : Range t r := ⟨by omega,by omega,by omega⟩
    have he : H (D t r) b a (D t r)= (D t r)^2+(F r:ℤ) := by
      rw [h.first.score,mul_comm b,h.prod]
    have hp : 0<H (D t r) b a (D t r) := by rw [he];have := hu.dpos;positivity
    obtain ⟨T,hs,hc,hh⟩ := realizer hz hp hel (h.first.cover hu)
    refine ⟨_,hs,hc,hh.trans ?_⟩
    rw [exact_A (by omega) hd,he,D];push_cast;rfl

end Broadcast.Grid
end
