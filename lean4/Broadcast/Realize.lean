import Broadcast.Alternate
import Broadcast.CertG
import Broadcast.CertI
import Broadcast.CertH00
import Broadcast.CertH01
import Broadcast.CertH10
import Broadcast.CertH11
import Broadcast.CertF

/-! Realization of checked patches. The extra linear inequalities
remain explicit in each application. -/
noncomputable section
namespace Broadcast.Linear
open Plane
variable {F : Patch} {W : Proof} {M : Motif} {a b c u t r R : ℝ}

theorem holds_cons {v : Point} {f : Form} {l : List Form} :
    Holds v (f::l) ↔ 0 ≤ f.val v ∧ Holds v l := by
  simp [Holds]
theorem holds_nil (v : Point) : Holds v [] := by simp [Holds]

theorem fill (he : F.accepts W = true) (hi : Function.Injective M.loc)
    (hu : 0 ≤ u)
    (param : ∀ x y, let v : Point := ⟨x,y,a,b,c,u⟩
      F.pattern v = M ∧ F.power.val v=t ∧ F.demand.val v=r ∧ F.radius.val v=R ∧ Holds v F.domain) :
    M.Filled t r R := by
  intro x y hx hx' hy hy'
  let v : Point := ⟨x,y,a,b,c,u⟩
  obtain ⟨hm,hp,hr,hd,hdom⟩ := param x y
  have h₁ := congrArg (fun m : Motif => m.D.1) hm
  have h₂ := congrArg (fun m : Motif => m.D.2) hm
  change F.dx.val v = M.D.1 at h₁
  change F.dy.val v = M.D.2 at h₂
  have hrow := F.in_rows hdom hu (by rw [hd,h₁]; exact hx) (by rw [hd,h₁]; exact hx')
    (by rw [hd,h₂]; exact hy) (by rw [hd,h₂]; exact hy')
  have hh := Patch.accepts_sound v he hrow (by rw [hm]; exact hi)
  rwa [hm,hp,hr] at hh

theorem full (he : F.accepts W = true) (hi : Function.Injective M.loc)
    (hu : 0 ≤ u) (hd : det M.A M.B ≠ 0) (hx : |M.A.1|+|M.B.1| ≤ 2*R)
    (hy : |M.A.2|+|M.B.2| ≤ 2*R)
    (param : ∀ x y, let v : Point := ⟨x,y,a,b,c,u⟩
      F.pattern v = M ∧ F.power.val v=t ∧ F.demand.val v=r ∧ F.radius.val v=R ∧ Holds v F.domain) :
    ∀ x, Served t r M.towers x :=
  M.all_points hd hx hy (fill he hi hu param)

theorem sole (he : F.accepts W = true) {p q z w : ℝ} (hu : 0 ≤ u)
    (hp : 0 < p) (hq : 0 ≤ q) (hz : 0 ≤ z) (hw : 0 < w)
    (hx : p+z ≤ 2*R) (hy : q+w ≤ 2*R)
    (param : ∀ x y, let v : Point := ⟨x,y,a,b,c,u⟩
      F.pattern v = ⟨(p,q),(-z,w),0⟩ ∧ F.power.val v=t ∧ F.demand.val v=r ∧
      F.radius.val v=R ∧ Holds v F.domain) :
    ∀ x, Served t r (basis p q z w) x := by
  have hd : det (p,q) (-z,w) ≠ 0 := by rw [det_basis,area]; positivity
  rw [basis,← Motif.single_towers]
  exact full he (M:=⟨(p,q),(-z,w),0⟩) (Motif.single_inj hd) hu hd
    (by simpa [abs_of_pos hp,abs_of_nonneg hz]) (by simpa [abs_of_nonneg hq,abs_of_pos hw]) param

end Broadcast.Linear
end
