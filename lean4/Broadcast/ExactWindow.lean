import Broadcast.Slack
import Broadcast.PositiveCopies
/-! In an optimal periodic grid every pair of distinct cores has
empty parity intersection. This need not assert empty real intersection. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid
open Long

theorem twist_add (x y : Pt) : twist (x+y)=twist x+twist y := by
  ext <;> simp [twist] <;> omega

theorem copies {T : Set Pt} (hp : DoublyPeriodic T) (p : Pt) :
    ∃ Z : Set Pt, 0 < density Z ∧ ∀ z ∈ Z, IsPeriod T (z-p) := by
  obtain ⟨u,v,hd,hu,hv⟩ := hp
  refine ⟨coset p u v,?_,?_⟩
  · rw [coset_density hd]
    have hh : 0 < |(det u v:ℝ)| := abs_pos.mpr (by exact_mod_cast hd)
    positivity
  · rintro z ⟨i,j,rfl⟩
    rw [show p+i • u+j • v-p=i • u+j • v by abel]
    exact (hu.mult i).add (hv.mult j)

structure LongOpt (t r : ℕ) (T : Set Pt) : Prop where
  hr : 2 ≤ r
  hd : 80*r ≤ 2*t-r
  hc : Covers t r T
  periodic : DoublyPeriodic T
  optimal : density T = delta t r

namespace LongOpt
variable {t r : ℕ} {T : Set Pt} (h : LongOpt t r T)

def a := params t r h.hr (by have := h.hd; have := h.hr; omega)

include h

theorem copies_window {p : Pt} (hp : p ∈ T) (b : ℕ) :
    ∃ V S Z, h.a.SmallSlack V S Z 1 ∧
      (∀ q ∈ S, q ∈ twist '' T) ∧
      ∀ q ∈ Z, ∃ z, q=twist (p+z) ∧ IsPeriod T z ∧
        ∀ x ∈ T, dist p x ≤ b → twist (x+z) ∈ S := by
  obtain ⟨R,hr,hR⟩ := copies h.periodic p
  let k := 14*r+t+b
  have ht : 0 < (2*(t:ℝ)-r) := by
    exact_mod_cast (show 0<2*(t:ℤ)-r by have := h.hd; have := h.hr; omega)
  obtain ⟨n,_,hn⟩ := recurrent (by positivity) (by norm_num : (0:ℝ)<1)
    (h.optimal.trans (exact_A h.hr h.hd)) hr k
  let S := sites T (n+k)
  have sm (z : Pt) (hz : z ∈ sites R n) (x : Pt) (hx : x ∈ T) (hd : dist p x ≤ b) :
      twist (x+(z-p)) ∈ S.image twist := by
    obtain ⟨hb,hz⟩ := mem_sites.mp hz
    refine mem_image_of_mem _ (mem_sites.mpr ⟨in_larger hb ?_,(hR z hz x).mpr hx⟩)
    dsimp [dist,k] at *; omega
  refine ⟨(box n).image twist,S.image twist,(sites R n).image twist,?_,?_,?_⟩
  · refine ⟨valid_image _,valid_image _,tested_image h.a rfl rfl ?_,?_,?_⟩
    · intro x hx
      apply le_trans (covers_iff_windows.mp h.hc _ x hx)
      apply total_le
      intro y hy _
      rw [mem_sites] at hy
      exact mem_sites.mpr ⟨by rw [mem_box] at hy ⊢; unfold k; omega,hy.2⟩
    · intro q hq
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
      simpa using sm z hz p hp (by simp [dist])
    · simp only [Params.slack,area,a,params,Int.toNat_natCast,card_image_of_injective _ twist_inj,
        box_card,S]
      push_cast
      linarith only [hn]
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact ⟨x,(mem_sites.mp hx).2,rfl⟩
  · intro q hq
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
    exact ⟨z-p,by simp,hR _ (mem_sites.mp hz).2,sm z hz⟩

theorem no_loss {S : Finset P} (hs : ∀ q ∈ S, q ∈ twist '' T) {q : P}
    (hq : q ∈ twist '' T) : h.a.loss S q = 0 := by
  obtain ⟨p,hp,rfl⟩ := hq
  suffices (core h.a.D (twist p)).filter (h.a.Shared S (twist p)) = ∅ by
    simp [Params.loss,area,this]
  apply eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨hy,x,hx,hne,hxy⟩ := mem_filter.mp hy
  obtain ⟨x,hxt,rfl⟩ := hs x hx
  obtain ⟨V',S',Z,hsl,_,hz⟩ := h.copies_window hp (dist p x)
  obtain ⟨q,hq,hl⟩ := hsl.sparse
  obtain ⟨z,rfl,_,hz⟩ := hz q hq
  have shift (u : Pt) (h₀ : y ∈ core h.a.D (twist u)) :
      y+twist z ∈ core h.a.D (twist (u+z)) := by
    rw [twist_add,mem_core]
    obtain ⟨h₁,h₂,h₃⟩ := mem_core.mp h₀
    have := valid_twist z
    unfold valid at *
    simp only [Prod.fst_add,Prod.snd_add]
    omega
  have hmem : y+twist z ∈ (core h.a.D (twist (p+z))).filter (h.a.Shared S' (twist (p+z))) :=
    mem_filter.mpr ⟨shift _ hy,_,⟨hz x hxt le_rfl,(by rw [twist_add,twist_add]; exact fun he => hne (add_right_cancel he)),shift _ hxy⟩⟩
  have hg := card_pos.mpr (show ( _ : Finset P).Nonempty from ⟨_,hmem⟩)
  have hh : h.a.loss S' (twist (p+z)) < 1 := by exact_mod_cast hl
  unfold Params.loss area at hh
  omega

end LongOpt
end Broadcast.Grid
end
