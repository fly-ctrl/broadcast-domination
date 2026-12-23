import Broadcast.Separation

/-! §§5–6. An injection for the clipped transverse intervals.
The factor of two in every count is retained throughout. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Long

theorem same_line {i : Bool} {p q : P} (hp : valid p) (hq : valid q)
    (hx : axis i p = axis i q)
    (hy : axis (!i) p / 2 = axis (!i) q / 2) : p = q := by
  have := axis_parity hp i
  have := axis_parity hq i
  exact axis_ext hx (by omega)

namespace Params
variable (a : Params)

/-- The pair is (supplier, receiver), k is a signed displacement. -/
def OnLine (i : Bool) (k : ℤ) (u : P × P) :=
  axis i u.2 = axis i u.1 + k ∧
  |axis (!i) u.2 - axis (!i) u.1| ≤ a.t-1

def line (T Z : Finset P) (i : Bool) (k : ℤ) :=
  (T ×ˢ Z).filter (a.OnLine i k)

theorem mem_line {T Z : Finset P} {i : Bool} {k : ℤ} {u : P × P} :
    u ∈ a.line T Z i k ↔ (u.1 ∈ T ∧ u.2 ∈ Z) ∧ a.OnLine i k u := by
  rw [line,mem_filter,mem_product]

theorem single_line {Z : Finset P} (hz : ∀ p ∈ Z, valid p) (q : P) (i : Bool) (k : ℤ) :
    2*((a.line {q} Z i k).card : ℤ) ≤ a.D+2*a.r := by
  let J := Icc ((axis (!i) q-a.t+1)/2) ((axis (!i) q+a.t-1)/2)
  have h : (a.line {q} Z i k).card ≤ J.card := by
    apply card_le_card_of_injOn (fun u => axis (!i) u.2 / 2)
    · rintro ⟨p,x⟩ hp
      rw [mem_coe, a.mem_line,mem_singleton] at hp
      obtain ⟨⟨rfl,_⟩,_,hy⟩ := hp
      change _ ∈ Icc _ _
      rw [mem_Icc]
      rw [abs_le] at hy
      dsimp at hy ⊢
      omega
    · rintro ⟨p,x⟩ hp ⟨p',y⟩ hp' he
      simp only [mem_coe,a.mem_line,mem_singleton,OnLine] at hp hp'
      obtain ⟨⟨h₁,hx⟩,h₂,_⟩ := hp
      obtain ⟨⟨h₁',hy⟩,h₂',_⟩ := hp'
      exact Prod.ext (h₁.trans h₁'.symm) (same_line (hz _ hx) (hz _ hy)
        (by rw [h₂,h₂',h₁,h₁']) he)
  unfold J at h
  rw [Int.card_Icc] at h
  have := a.hr
  have := a.he
  have := a.tpos
  omega

def jump := (17*a.r+1)/2
def sep := a.D-16*a.r

/-- Which of three consecutive bands contains the transverse center? -/
def displacement (c y : ℤ) :=
  let z := y-(c-a.W-a.t+1)
  if z < a.sep then 0 else if z < 2*a.sep then a.jump else 2*a.jump

theorem jump_bounds (c y : ℤ) :
    0 ≤ a.displacement c y ∧ a.displacement c y ≤ 2*a.jump := by
  have : 0 ≤ a.jump := by unfold jump; have := a.hr; omega
  dsimp [displacement]
  split_ifs <;> omega

theorem jump_gap {c y y' : ℤ} (hy : c-a.W-a.t+1 ≤ y)
    (hy' : y' ≤ c+a.W+a.t-1) (hs : y+a.sep ≤ y') :
    a.displacement c y + a.jump ≤ a.displacement c y' := by
  have hj : 0 ≤ a.jump := by unfold jump; have := a.hr; omega
  have hr := a.hr
  have hd := a.hd
  have he := a.he
  have hspan : 2*a.W+2*a.t-2 < 3*a.sep := by unfold W sep; omega
  dsimp [displacement]
  split_ifs <;> omega

theorem jump_strict {c y y' z z' : ℤ}
    (hc : |z-c| ≤ a.W) (hc' : |z'-c| ≤ a.W)
    (hz : |z-y| ≤ a.t-1) (hz' : |z'-y'| ≤ a.t-1) (hs : y+a.sep ≤ y') :
    z/2+a.displacement c y < z'/2+a.displacement c y' := by
  rw [abs_le] at hc hc' hz hz'
  have h := a.jump_gap (c := c) (by omega) (by omega) hs
  unfold jump at h
  unfold sep at hs
  have := a.he
  omega

def encode (c : P) (i : Bool) (u : P × P) :=
  axis (!i) u.2/2 + a.displacement (axis (!i) c) (axis (!i) u.1)

theorem band_inj {S : Finset P} {c : P} {i : Bool} {k : ℤ} {u v : P × P}
    (hu : u.1 ∈ S ∧ a.Good S u.1 ∧ valid u.2 ∧ close a.W u.2 c ∧ a.OnLine i k u)
    (hv : v.1 ∈ S ∧ a.Good S v.1 ∧ valid v.2 ∧ close a.W v.2 c ∧ a.OnLine i k v)
    (hw : |axis i u.2 - axis i v.2| ≤ a.W)
    (he : a.encode c i u = a.encode c i v) : u = v := by
  obtain ⟨_,hg,hp,hc,hx,hy⟩ := hu
  obtain ⟨hq,_,hp',hc',hx',hy'⟩ := hv
  by_cases hh : u.1 = v.1
  · apply Prod.ext hh
    unfold encode at he
    rw [hh] at he hx
    exact same_line hp hp' (hx.trans hx'.symm) (add_right_cancel he)
  have hsep := a.sep_W hg hq hh (i := i) (by rwa [hx,hx',add_sub_add_right_eq_sub] at hw)
  have h : axis (!i) u.1+a.sep ≤ axis (!i) v.1 ∨ axis (!i) v.1+a.sep ≤ axis (!i) u.1 := by
    unfold sep
    rw [abs_eq_max_neg] at hsep
    omega
  rcases h with h|h
  · exact ((a.jump_strict (close_axis hc _) (close_axis hc' _) hy hy' h).ne he).elim
  · exact ((a.jump_strict (close_axis hc' _) (close_axis hc _) hy' hy h).ne he.symm).elim

theorem band_count {S : Finset P} {c : P} {i : Bool} {k : ℤ} {E : Finset (P × P)}
    (hu : ∀ u ∈ E, u.1 ∈ S ∧ a.Good S u.1 ∧ valid u.2 ∧ close a.W u.2 c ∧ a.OnLine i k u)
    (hw : ∀ u ∈ E, ∀ v ∈ E, |axis i u.2 - axis i v.2| ≤ a.W) :
    2*(E.card : ℤ) ≤ a.D+65*a.r := by
  let J := Icc ((axis (!i) c-a.W)/2) ((axis (!i) c+a.W)/2+2*a.jump)
  have h : E.card ≤ J.card := by
    apply card_le_card_of_injOn (a.encode c i)
    · intro u h
      have hz := close_axis (hu u h).2.2.2.1 (!i)
      rw [abs_le] at hz
      have := a.jump_bounds (axis (!i) c) (axis (!i) u.1)
      rw [mem_coe]
      unfold J encode
      rw [mem_Icc]
      omega
    · exact fun u hu' v hv' => a.band_inj (hu u hu') (hu v hv') (hw u hu' v hv')
  unfold J at h
  rw [Int.card_Icc] at h
  have := a.hr
  have := a.hd
  unfold W jump at h
  omega

theorem clipped {S T Z : Finset P} {c : P}
    (ht : ∀ q ∈ T, q ∈ S ∧ a.Good S q)
    (hz : ∀ p ∈ Z, valid p ∧ close a.W p c) (i : Bool) (k : ℤ) :
    2*((a.line T Z i k).card:ℤ) ≤ 2*(a.D+65*a.r) := by
  let E := a.line T Z i k
  let f := fun u : P × P => axis i u.2 ≤ axis i c
  have hu : ∀ u ∈ E, u.1 ∈ S ∧ a.Good S u.1 ∧ valid u.2 ∧ close a.W u.2 c ∧ a.OnLine i k u := by
    intro u h
    obtain ⟨⟨ht',hz'⟩,hl⟩ := (a.mem_line).mp h
    exact ⟨(ht _ ht').1,(ht _ ht').2,(hz _ hz').1,(hz _ hz').2,hl⟩
  have h1 : 2*((E.filter f).card:ℤ) ≤ a.D+65*a.r := by
    refine a.band_count (fun u h => hu u (mem_filter.mp h).1) ?_
    intro u h v h'
    obtain ⟨h,hx⟩ := mem_filter.mp h
    obtain ⟨h',hy⟩ := mem_filter.mp h'
    have hv := close_axis (hu v h').2.2.2.1 i
    have hw := close_axis (hu u h).2.2.2.1 i
    rw [abs_le] at hv hw ⊢
    unfold f at hx hy
    omega
  have h2 : 2*((E.filter (fun u => ¬ f u)).card:ℤ) ≤ a.D+65*a.r := by
    refine a.band_count (fun u h => hu u (mem_filter.mp h).1) ?_
    intro u h v h'
    obtain ⟨h,hx⟩ := mem_filter.mp h
    obtain ⟨h',hy⟩ := mem_filter.mp h'
    have hv := close_axis (hu v h').2.2.2.1 i
    have hw := close_axis (hu u h).2.2.2.1 i
    rw [abs_le] at hv hw ⊢
    unfold f at hx hy
    omega
  have h := card_filter_add_card_filter_not (s := E) f
  change 2*(E.card:ℤ) ≤ _
  omega

end Params
end Broadcast.Long
end
