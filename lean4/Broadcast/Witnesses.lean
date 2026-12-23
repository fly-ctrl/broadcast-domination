import Broadcast.Ray
import Broadcast.SideCosts

/-! Three parity-preserving probes per ray suffice in §6. -/
open Finset
namespace Broadcast.Long.Params
variable (a : Params)

def flank (S : Finset P) (p : P) (i j : Bool) (q : P) :=
  a.Near S p q ∧ a.miss j (axis (!i) p) (axis (!i) q) ∧
  |axis (!i) p-axis (!i) q| ≤ a.t-1

theorem flank_of {S : Finset P} {p q : P} {i j b : Bool} {k : ℤ}
    (ho : a.Offset b k) (hq : q ∈ S) (hs : 0 < a.sig (move i k p) q)
    (hm : a.miss j (axis (!i) p) (axis (!i) q)) : a.flank S p i j q := by
  refine ⟨a.nearby hq (a.move_close ho i p) hs,hm,?_⟩
  simpa using close_axis (a.sig_pos.mp hs) (!i)

theorem flank_sep {S : Finset P} {p u v : P} {i j : Bool} (hr : a.Regular S p)
    (hu : a.flank S p i j u) (hv : a.flank S p i j v) (h : u ≠ v) :
    a.D-(5*a.r+a.r/10) ≤ |axis i u-axis i v| := by
  have he : |axis (!i) u-axis (!i) v| ≤ a.r/2 := by
    obtain ⟨_,hh,h₁⟩ := hu
    obtain ⟨_,hg,h₂⟩ := hv
    have := a.he
    rw [abs_le] at h₁ h₂ ⊢
    cases j <;> simp [miss] at hh hg <;> omega
  simpa only [Bool.not_not] using
    a.sep_ray (hr u hu.1.1 hu.1.2) hv.1.1 h he

theorem flank_exhaust {S : Finset P} {p u v w : P} {i j : Bool} (hr : a.Regular S p)
    (hu : a.flank S p i j u) (hv : a.flank S p i j v) (hw : a.flank S p i j w)
    (hn : u ≠ v) : w = u ∨ w = v := by
  by_contra! h
  have h₁ := a.flank_sep hr hu hv hn
  have h₂ := a.flank_sep hr hw hu h.1
  have h₃ := a.flank_sep hr hw hv h.2
  have hx := close_axis hu.1.2 i
  have hy := close_axis hv.1.2 i
  have hz := close_axis hw.1.2 i
  have he : a.W < a.D-(5*a.r+a.r/10) := by
    have := a.W_lt
    have := a.hr
    omega
  rw [abs_le] at hx hy hz
  rw [abs_eq_max_neg] at h₁ h₂ h₃
  omega

theorem no_repeat {S : Finset P} {p : P} {i j b : Bool} {k l : ℤ}
    (hr : a.Regular S p) (hk : a.Offset b k) (hl : a.Offset b l)
    (hsep : 6*a.r + a.r/10 ≤ |k-l|)
    (h : a.Double S p i j k) (h' : a.Double S p i j l) : False := by
  obtain ⟨u,hu,v,hv,hn,hu',hv',hmu,hmv⟩ := h
  obtain ⟨x,hx,y,hy,hne,hx',hy',hmx,hmy⟩ := h'
  have hU := a.flank_of hk hu hu' hmu
  have hV := a.flank_of hk hv hv' hmv
  have hX := a.flank_of hl hx hx' hmx
  have hY := a.flank_of hl hy hy' hmy
  have hes (q : P) (hq : a.flank S p i j q) : 0 < a.sig (move i l p) q := by
    rcases a.flank_exhaust hr hX hY hq hne with rfl|rfl <;> assumption
  have h1 := close_axis (a.sig_pos.mp hu') i
  have h2 := close_axis (a.sig_pos.mp hv') i
  have h3 := close_axis (a.sig_pos.mp (hes u hU)) i
  have h4 := close_axis (a.sig_pos.mp (hes v hV)) i
  rw [axis_move,abs_le] at h1 h2 h3 h4
  have h5 := a.flank_sep hr hU hV hn
  rw [abs_eq_max_neg] at h5 hsep
  have := a.he
  omega

theorem three_probes {S : Finset P} {p : P} {i b : Bool} {k l m : ℤ}
    (hp : valid p) (hz : a.Hole S p) (ht : a.Tested S p) (hr : a.Regular S p)
    (hk : a.Offset b k) (hl : a.Offset b l) (hm : a.Offset b m)
    (hkl : 6*a.r+a.r/10 ≤ |k-l|) (hkm : 6*a.r+a.r/10 ≤ |k-m|)
    (hlm : 6*a.r+a.r/10 ≤ |l-m|) : ∃ z, a.Witness S p i b z := by
  by_contra hn
  have h0 := a.need_double hp hz ht hn hk
  have h1 := a.need_double hp hz ht hn hl
  have h2 := a.need_double hp hz ht hn hm
  rcases h0 with h|h
  · have hs := h1.resolve_left (a.no_repeat hr hk hl hkl h)
    exact a.no_repeat hr hl hm hlm hs (h2.resolve_left (a.no_repeat hr hk hm hkm h))
  · have hs := h1.resolve_right (a.no_repeat hr hk hl hkl h)
    exact a.no_repeat hr hl hm hlm hs (h2.resolve_right (a.no_repeat hr hk hm hkm h))

theorem witnesses {S : Finset P} {p : P} (hp : valid p) (hz : a.Hole S p)
    (ht : a.Tested S p) (hr : a.Regular S p) (i b : Bool) : ∃ z, a.Witness S p i b z := by
  let k := 2*((a.r+3)/4)
  let d := 6*a.r+2*(a.r/10)
  have h := a.hr
  apply a.three_probes (k := sign b k) (l := sign b (k+d)) (m := sign b (k+2*d)) hp hz ht hr
  all_goals cases b <;> simp [Offset,sign,k,d,abs_eq_max_neg] <;> omega

end Broadcast.Long.Params
