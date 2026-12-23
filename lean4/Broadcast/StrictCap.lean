import Broadcast.ShellPair
/-! Section 19. Consecutive shell points share their unique partner.
Continuing across the two upper quadrants would give the same
partner on opposite axes. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid
open Shell
variable {t r k : ℕ} {T : Set Pt}
namespace Lossless
variable {c w : Pt} {x y : ℤ} (h : Lossless t r k T)
include h

theorem consecutive (hx : 1≤x) (hy : 1≤y) (hk : x+y=(k:ℤ)+1)
    (hc : c∈T) (e : Dir) (b : Bool) :
    ∃ u∈rest t T c (loc c e b (x-1) y), u∈rest t T c (loc c e b x (y-1)) := by
  obtain ⟨u,hu,hd⟩ : ∃ u∈rest t T c (loc c e b x y), dist (loc c e b x y) u+1<t := by
    by_cases hi : 2≤x
    · exact h.extend hi hy hk hc e b
    have hs := h.extend (show 2≤y by have := h.shell;omega) hx (by omega) hc (perp e b) e.2
    rwa [loc_swap] at hs
  obtain ⟨hn,ha,_⟩ := (in_rest h.enough).mp hu
  obtain ⟨a,d,rfl⟩ := local_coords c e b u
  rw [loc_dist] at hd
  exact ⟨_,(in_rest h.enough).mpr ⟨hn,ha,by rw [loc_dist];omega⟩,
    (in_rest h.enough).mpr ⟨hn,ha,by rw [loc_dist];omega⟩⟩

theorem along (hc : c∈T) (e : Dir) (b : Bool)
    (hw : w∈rest t T c (loc c e b 0 k)) (i : ℕ) (hi : i≤k) :
    w∈rest t T c (loc c e b i ((k:ℤ)-i)) := by
  induction i with
  | zero => simpa using hw
  | succ i ih =>
    obtain ⟨u,hu,hu'⟩ := h.consecutive (show 1≤(i:ℤ)+1 by omega)
      (show 1≤(k:ℤ)-i by omega) (by omega) hc e b
    rw [add_sub_cancel_right] at hu
    have hp : dist (loc c e b i ((k:ℤ)-i)) c=k := by rw [loc_norm];omega
    have he := (h.one_partner hc hp).unique (ih (by omega)) hu
    rw [he,Nat.cast_succ,show (k:ℤ)-(i+1)=k-i-1 by omega]
    exact hu'

theorem impossible : False := by
  obtain ⟨c,hc⟩ := h.has_center
  let e : Dir := (false,true)
  have hp : dist (loc c e true 0 k) c=k := by rw [loc_norm];omega
  obtain ⟨w,hw,_⟩ := h.one_partner hc hp
  have hh : w∈rest t T c (loc c (opp e) true 0 k) := by
    simpa [loc,opp,e] using hw
  have h₁ := (in_rest h.enough).mp (h.along hc e true hw k le_rfl)
  have h₂ := (in_rest h.enough).mp (h.along hc (opp e) true hh k le_rfl)
  have hf := h.far hc h₁.2.1 h₁.1
  obtain ⟨a,d,rfl⟩ := local_coords c e true w
  have hi := h₁.2.2
  have hj := h₂.2.2
  rw [sub_self,loc_ax,ax_dist] at hi
  rw [sub_self,loc_ax,opp_ax,ax_dist] at hj
  rw [loc_norm] at hf
  have := h.shell;omega

end Lossless

theorem strict_capped_mass (hr : 3≤r) (ht : r≤t) :
    (r:ℝ)/mass t r < delta t r := by
  rcases ht.eq_or_lt with rfl|hlt
  · exact raw_strict hr (by omega) le_rfl
  have hm := le_delta (feasible ht) (fun _ hu => counting hu ht (.inl le_rfl))
  apply lt_of_le_of_ne hm
  intro he
  obtain ⟨T,hT⟩ := infimum_perfect ht (.inl le_rfl) (by omega) (feasible ht) he.symm
  exact (show Lossless t r (t-r+1) T from ⟨hr,by omega,by omega,hT⟩).impossible

theorem strict_capped (hr : 3≤r) (ht : r≤t) :
    2/((2*(t:ℝ)-r)^2+((r:ℝ)^2+2)/3) < delta t r := by
  refine lt_of_eq_of_lt ?_ (strict_capped_mass hr ht)
  rw [mass_formula ht]
  have hr' : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  field_simp
  ring

end Broadcast.Grid
end
