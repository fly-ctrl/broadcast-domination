import Broadcast.NetRigidity
import Broadcast.ExactWindow
import Broadcast.GridOrbit

/-! Exact edge witnesses on the parity grid for r ≥ 4. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid
open Long Plane

structure AChoice (r : ℕ) (D a b : ℤ) : Prop where
  left : 0<a
  right : 0<b
  size : a+b ≤ r
  pa : a%2=D%2
  pb : b%2=D%2
  prod : a*b=(F r:ℤ)

variable {t r : ℕ} {T : Set Pt} {p : Pt} {D a b : ℤ}

theorem AChoice.widths (h : AChoice r D a b) (s : Bool) :
    Widths r (F r) (orient s (a:ℝ)) (orient s (b:ℝ)) := by
  have ha : (0:ℝ)<a := by exact_mod_cast h.left
  have hb : (0:ℝ)<b := by exact_mod_cast h.right
  constructor
  · cases s <;> simp [orient,abs_of_pos ha,abs_of_pos hb] <;> exact_mod_cast h.size
  · cases s <;> simp [orient] <;> exact_mod_cast h.prod

def uvSet (T : Set Pt) := uv '' (embed '' T)

theorem uv_mem (hp : p ∈ T) : embed (twist p) ∈ uvSet T :=
  ⟨_,⟨p,hp,rfl⟩,uv_twist p⟩

theorem uv_site {x : Plane.Pt} (hx : x ∈ uvSet T) : ∃ p ∈ T, x = embed (twist p) := by
  obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := hx
  exact ⟨p,hp,uv_twist p⟩

theorem transfer_step {i : Bool} {z y : Pt} {u v : ℤ}
    (hz : IsPeriod T z) (hy : y ∈ T)
    (h₁ : |orient i ((twist y).1-(twist (p+z)).1)-u| ≤ 0)
    (h₂ : |orient i ((twist y).2-(twist (p+z)).2)-v| ≤ 0) :
    embed (twist p) + orient i ((u:ℝ),(v:ℝ)) ∈ uvSet T := by
  have ht := uv_mem ((hz.neg y).mpr hy)
  convert ht using 1
  have he : twist p+orient i (u,v)=twist (y+ -z) := by
    rw [twist_add] at h₁ h₂ ⊢
    have hn : twist (-z)= -twist z := by ext <;> simp [twist] <;> omega
    rw [hn]
    cases i <;> simp [orient,abs_le,Prod.ext_iff] at h₁ h₂ ⊢ <;> omega
  rw [← he]
  cases i <;> ext <;> simp [orient,embed]

namespace LongOpt
variable (h : LongOpt t r T)
include h

theorem allowance (hr : 4 ≤ r) : 1 ≤ h.a.allowance := by
  have ha := h.a.F_sandwich.1
  have hu : 4 ≤ (h.a.r/2)^2 := by
    have hv : 2 ≤ h.a.r/2 := by change 2 ≤ (r:ℤ)/2; omega
    nlinarith
  unfold Params.allowance; omega

theorem apart {x y : Plane.Pt} (hx : x ∈ uvSet T) (hy : y ∈ uvSet T) (hne : x ≠ y) :
    (h.a.D:ℝ)-1 ≤ boxDist x y := by
  obtain ⟨p,hp,rfl⟩ := uv_site hx
  obtain ⟨q,hq,rfl⟩ := uv_site hy
  have hh : twist p ≠ twist q := fun he => hne (by rw [he])
  have hg : h.a.D-1 ≤ max |(twist p).1-(twist q).1| |(twist p).2-(twist q).2| := by
    by_contra! hlt
    have hl := h.a.overlap (S:={twist q}) (mem_singleton_self _) hh (by omega) (by omega)
    rw [h.no_loss (by simpa using (show twist q ∈ twist '' T from ⟨q,hq,rfl⟩)) ⟨p,hp,rfl⟩] at hl
    have hu := mul_le_mul
      (show 2 ≤ h.a.D-|(twist p).1-(twist q).1| by omega)
      (show 2 ≤ h.a.D-|(twist p).2-(twist q).2| by omega) (by decide) (by omega)
    omega
  simp only [boxDist,embed]
  exact_mod_cast hg

theorem incident (hr : 4 ≤ r) (hp : p ∈ T) (i j : Bool) :
    ∃ a b : ℤ, ∃ s : Bool, AChoice r h.a.D a b ∧
      Incident (uvSet T) (embed (twist p)) h.a.D (orient s (a:ℝ)) (orient s (b:ℝ)) i j := by
  obtain ⟨V,S,Z,hsl,hs,hz⟩ := h.copies_window hp 0
  obtain ⟨q,hq,f,x,hx,hf,he,hd⟩ := hsl.corner (i,j) (by exact_mod_cast h.allowance hr)
  have hn : ¬h.a.Strong S f := by
    rintro ⟨y,hy,hhu⟩
    rw [Params.Heavy,h.no_loss hs (hs _ (hx.near hy).1)] at hhu
    have := h.a.hd; have := h.a.hr; omega
  obtain ⟨ha,hb,_⟩ := hx.matched_parity hsl.valid_s hn
  have hg : h.a.defect S f = 0 := by
    have h₁ : h.a.defect S f < 1 := by exact_mod_cast hd
    have h₂ : 0 ≤ h.a.defect S f := sub_nonneg.mpr (hx.room_cost hsl.valid_s)
    omega
  rw [Params.defect,if_neg hn,hx.matched_area hsl.valid_s hn,Params.allowance] at hg
  have ht : h.a.width f*h.a.height f = (F r:ℤ) := by
    rw [show h.a.r.toNat=r by simp [a,params]] at hg
    omega
  have hs' := hx.edges hf (.inl hn) (le_refl 0) (by decide)
  rw [he] at hs'
  obtain ⟨u,hu,v,hv,s,h₁,h₂,h₃,h₄⟩ := hs'
  obtain ⟨z,rfl,hper,_⟩ := hz _ hq
  obtain ⟨u,hut,rfl⟩ := hs u hu
  obtain ⟨v,hvt,rfl⟩ := hs v hv
  have hu' := transfer_step hper hut h₁ h₂
  have hv' := transfer_step hper hvt (u:=-orient s (h.a.width f)) (by rw [sub_neg_eq_add]; exact h₃) h₄
  refine ⟨_,_,s,⟨hx.size.1,hx.size.2.1,hx.size.2.2,ha,hb,ht⟩,?_⟩
  cases s <;> simpa only [Incident,orient,ite_true,Bool.false_eq_true,ite_false,Int.cast_neg] using And.intro hu' hv'

theorem net (hr : 4 ≤ r) :
    CornerNet (uvSet T) h.a.D r (F r) ((h.a.D:ℝ)-1) := by
  have hp := h.allowance hr
  rw [Params.allowance,show h.a.r.toNat=r by simp [a,params]] at hp
  have hd : 80*(r:ℤ) ≤ h.a.D := h.a.hd
  refine ⟨by exact_mod_cast (show 0<F r by omega),by exact_mod_cast h.a.pos,?_,?_,fun _ hx _ hy => h.apart hx hy,?_⟩
  · exact_mod_cast (show 2*(r:ℤ)<h.a.D-1 by omega)
  · exact_mod_cast (show h.a.D+(r:ℤ)<2*(h.a.D-1) by omega)
  · intro x hx i j
    obtain ⟨p,hp,rfl⟩ := uv_site hx
    obtain ⟨a,b,s,ha,hb⟩ := h.incident hr hp i j
    exact ⟨_,_,ha.widths s,hb⟩

end LongOpt
end Broadcast.Grid
end
