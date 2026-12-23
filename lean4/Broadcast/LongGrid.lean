import Broadcast.Window

/-! §7. Integer long-range lower bound for arbitrary sets. The window
margin is fixed before taking the limsup. -/
open Finset
noncomputable section
namespace Broadcast.Grid
open Long

def twist (p : Pt) : P := (p.1+p.2,p.1-p.2)

theorem twist_inj : Function.Injective twist := by
  intro p q h
  rw [twist,twist,Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

theorem valid_twist (p : Pt) : valid (twist p) := by
  dsimp [valid,twist]
  omega

theorem exists_twist {z : P} (hz : valid z) : ∃ p, twist p = z := by
  refine ⟨((z.1+z.2)/2,(z.1-z.2)/2),?_⟩
  unfold valid at hz
  apply Prod.ext <;> dsimp [twist] <;> omega

theorem twist_dist (p q : Pt) :
    max |(twist p).1-(twist q).1| |(twist p).2-(twist q).2| = (dist p q:ℤ) := by
  simp only [twist,abs_eq_max_neg,dist]
  omega

theorem twist_sig {a : Params} {t : ℕ} (ha : a.t = t) (p q : Pt) :
    a.sig (twist p) (twist q) = (power t p q : ℤ) := by
  rw [Params.sig,twist_dist,ha,power]
  omega

theorem valid_image (S : Finset Pt) : ∀ q ∈ S.image twist, valid q := by
  intro q hq
  obtain ⟨p,_,rfl⟩ := mem_image.mp hq
  exact valid_twist _

theorem tested_image {t r n : ℕ} {S : Finset Pt} (a : Params) (ha : a.t = t)
    (hb : a.r = r) (h : ∀ p ∈ box (n+14*r), r ≤ ∑ q ∈ S, power t p q) :
    ∀ p ∈ (box n).image twist, a.Tested (S.image twist) p := by
  intro p hp z hz hc
  obtain ⟨p,hpb,rfl⟩ := mem_image.mp hp
  obtain ⟨z,rfl⟩ := exists_twist hz
  have hd : (dist z p : ℤ) ≤ 14*a.r := by
    rw [← twist_dist]
    exact max_le hc.1 hc.2
  have ht : dist p z ≤ 14*r := by
    unfold dist at hd ⊢
    omega
  rw [Params.Supply,sum_image twist_inj.injOn,hb]
  simp_rw [twist_sig ha,← Nat.cast_sum]
  exact_mod_cast h z (in_larger hpb ht)

def params (t r : ℕ) (hr : 2 ≤ r) (hd : 80*(r:ℤ) ≤ 2*t-r) : Params :=
  ⟨t,r,2*t-r,by omega,rfl,hd⟩

theorem long_window {t r n : ℕ} {S : Finset Pt} (hr : 2 ≤ r) (hd : 80*(r:ℤ) ≤ 2*t-r)
    (h : ∀ p ∈ box (n+14*r), r ≤ ∑ q ∈ S, power t p q) :
    2*((box n).card:ℤ) ≤ S.card*((2*(t:ℤ)-r)^2+(F r:ℤ)) := by
  let a := params t r hr hd
  have hw := a.window (valid_image (box n)) (valid_image S) (tested_image a rfl rfl h)
  rw [area,card_image_of_injective _ twist_inj,card_image_of_injective _ twist_inj] at hw
  simpa only [a,params,Int.toNat_natCast] using hw

theorem long_bound {t r : ℕ} {T : Set Pt} (hr : 2 ≤ r) (hd : 80*r ≤ 2*t-r)
    (h : Covers t r T) :
    2 / ((2*(t:ℝ)-r)^2 + F r) ≤ density T := by
  have hd' : 80*(r:ℤ) ≤ 2*t-r := by omega
  have ht : 0 < 2*(t:ℝ)-r := by exact_mod_cast (by omega : 0 < 2*(t:ℤ)-r)
  apply le_density (14*r+t)
  intro n
  have hw := long_window hr hd' ((covers_iff_windows.mp h) (n+14*r))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),← add_assoc]
  exact_mod_cast hw

theorem exact_A {t r : ℕ} (hr : 2 ≤ r) (hd : 80*r ≤ 2*t-r) :
    delta t r = 2 / ((2*(t:ℝ)-r)^2 + F r) :=
  le_antisymm (grid_A hr (by omega))
    (le_delta (feasible (by omega : r ≤ t)) (fun _ h => long_bound hr hd h))

end Broadcast.Grid
end
