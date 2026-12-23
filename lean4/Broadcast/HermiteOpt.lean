import Broadcast.HermiteRange
import Broadcast.StandardLong
/-! An exact reference implementation of the mathematical enumeration
in §32. It may scan from index one, avoiding any dependence on a
predicted minimum, spacing test or hand-selected set of probes. -/
namespace Broadcast.Grid.Hermite
open Finset
variable {t r : ℕ} {h k : Code} {T : Set Pt} {s : Bool}

def allowed (s : Bool) (T : Set Pt) := Single T ∧ (s=true → Standard T)

def pool (s : Bool) (t r : ℕ) :=
  (catalogue t r).filter fun h => s=true → h.g=1

def winners (s : Bool) (t r : ℕ) :=
  let a := pool s t r
  a.filter fun h => ∀ k∈a, index k ≤ index h

theorem good_single (hh : Good h) : Single (basis h) := by
  have hd := determinant hh
  exact ⟨0,_,_,hd.1.symm ▸ hd.2.ne',rfl⟩

theorem in_pool (hr : 0<r) (ht : r≤t) :
    h∈pool s t r ↔ Good h ∧ allowed s (basis h) ∧ Covers t r (basis h) := by
  rw [pool,mem_filter,catalogue_iff hr ht]
  exact ⟨fun ⟨⟨hh,hc⟩,hs⟩ => ⟨hh,⟨good_single hh,fun he => (standard hh).mpr (hs he)⟩,hc⟩,
    fun ⟨hh,hs,hc⟩ => ⟨⟨hh,hc⟩,fun he => (standard hh).mp (hs.2 he)⟩⟩

theorem represent (hr : 0<r) (ht : r≤t) (hs : allowed s T) (hc : Covers t r T) :
    ∃ h∈pool s t r, density T = density (basis h) := by
  obtain ⟨⟨p,u,v,hd,rfl⟩,ha⟩ := hs
  obtain ⟨h,⟨hh,he⟩,_⟩ := canonical hd
  refine ⟨h,(in_pool hr ht).mpr ⟨hh,⟨good_single hh,?_⟩,?_⟩,?_⟩
  · rw [←he]
    exact fun hs => standard_from hd (ha hs).projection
  · rw [←he]
    exact unshift_coset hc
  rw [←he,coset_density hd,coset_density hd]

theorem compare (hh : Good h) (hk : Good k) :
    density (basis h) ≤ density (basis k) ↔ index k ≤ index h := by
  have h₁ : (0:ℝ)<h.a*h.g := by exact_mod_cast (determinant hh).2
  have h₂ : (0:ℝ)<k.a*k.g := by exact_mod_cast (determinant hk).2
  rw [fraction hh,fraction hk,one_div_le_one_div h₁ h₂,index,index]
  norm_cast

theorem winning (hr : 0<r) (ht : r≤t) :
    h∈winners s t r ↔ Good h ∧ allowed s (basis h) ∧ Covers t r (basis h) ∧
      ∀ T, allowed s T → Covers t r T → density (basis h) ≤ density T := by
  rw [winners,mem_filter,in_pool hr ht]
  constructor
  · rintro ⟨⟨hh,ha,hc⟩,hx⟩
    refine ⟨hh,ha,hc,?_⟩
    intro T hs ht'
    obtain ⟨k,hk,he⟩ := represent hr ht hs ht'
    rw [he,compare hh ((in_pool hr ht).mp hk).1]
    exact hx k hk
  rintro ⟨hh,hs,hc,hx⟩
  refine ⟨⟨hh,hs,hc⟩,?_⟩
  intro k hk
  obtain ⟨hg,ha,hb⟩ := (in_pool hr ht).mp hk
  exact (compare hh hg).mp (hx _ ha hb)

end Broadcast.Grid.Hermite
