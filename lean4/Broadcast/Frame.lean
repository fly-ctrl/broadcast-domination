import Broadcast.Witnesses

/-! From axial witnesses to exactly four nearby suppliers. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Long

@[ext] structure Frame where
  w : P
  e : P
  s : P
  n : P

def Frame.pts (f : Frame) : Finset P := {f.w,f.e,f.s,f.n}

@[simp] theorem Frame.mem {f : Frame} {q : P} :
    q ∈ f.pts ↔ q = f.w ∨ q = f.e ∨ q = f.s ∨ q = f.n := by simp [Frame.pts]

abbrev Corner := Bool × Bool

def sector (p q : P) : Corner := (decide (p.1 ≤ q.1),decide (p.2 ≤ q.2))

theorem sector_eq {p q u v : P} : sector p q = sector u v ↔
    ((p.1 ≤ q.1 ↔ u.1 ≤ v.1) ∧ (p.2 ≤ q.2 ↔ u.2 ≤ v.2)) := by
  simp [sector]

namespace Params

structure At (a : Params) (S : Finset P) (p : P) (f : Frame) : Prop where
  hp : valid p
  hz : a.Hole S p
  ht : a.Tested S p
  hr : a.Regular S p
  hw : a.Witness S p false false f.w
  he : a.Witness S p false true f.e
  hs : a.Witness S p true false f.s
  hn : a.Witness S p true true f.n

theorem frame (a : Params) {S : Finset P} {p : P} (hp : valid p) (hz : a.Hole S p)
    (ht : a.Tested S p) (hr : a.Regular S p) : ∃ f, a.At S p f := by
  obtain ⟨w,hw⟩ := a.witnesses hp hz ht hr false false
  obtain ⟨e,he⟩ := a.witnesses hp hz ht hr false true
  obtain ⟨s,hs⟩ := a.witnesses hp hz ht hr true false
  obtain ⟨n,hn⟩ := a.witnesses hp hz ht hr true true
  exact ⟨⟨w,e,s,n⟩,hp,hz,ht,hr,hw,he,hs,hn⟩

namespace At

variable {a : Params} {S : Finset P} {p : P} {f : Frame} (h : a.At S p f)
include h

theorem near {q : P} (hq : q ∈ f.pts) : a.Near S p q := by
  rcases Frame.mem.mp hq with rfl|rfl|rfl|rfl
  · exact h.hw.1
  · exact h.he.1
  · exact h.hs.1
  · exact h.hn.1

theorem good {q : P} (hq : q ∈ f.pts) : a.Good S q :=
  h.hr q (h.near hq).1 (h.near hq).2

theorem bounds :
    f.w.1 + (a.D+1)/2 ≤ p.1 ∧ p.1 < f.e.1-a.D/2 ∧
    f.s.2 + (a.D+1)/2 ≤ p.2 ∧ p.2 < f.n.2-a.D/2 ∧
    (f.w.2-a.D/2 ≤ p.2 ∧ p.2 < f.w.2+(a.D+1)/2) ∧
    (f.e.2-a.D/2 ≤ p.2 ∧ p.2 < f.e.2+(a.D+1)/2) ∧
    (f.s.1-a.D/2 ≤ p.1 ∧ p.1 < f.s.1+(a.D+1)/2) ∧
    (f.n.1-a.D/2 ≤ p.1 ∧ p.1 < f.n.1+(a.D+1)/2) :=
  ⟨h.hw.2.1,h.he.2.1,h.hs.2.1,h.hn.2.1,h.hw.2.2,h.he.2.2,h.hs.2.2,h.hn.2.2⟩

theorem distinct :
    f.w ≠ f.e ∧ f.w ≠ f.s ∧ f.w ≠ f.n ∧ f.e ≠ f.s ∧ f.e ≠ f.n ∧ f.s ≠ f.n := by
  have := h.bounds
  have := a.pos
  repeat' apply And.intro
  all_goals rw [Ne,Prod.ext_iff]; omega

theorem four : f.pts.card = 4 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.distinct
  simp [Frame.pts,h₁,h₂,h₃,h₄,h₅,h₆]

theorem quadrant {u v : P} (hu : a.Near S p u) (hv : a.Near S p v)
    (hs : sector p u = sector p v) : u = v := by
  apply a.unique (h.hr u hu.1 hu.2) hv.1
  rw [sector_eq] at hs
  have h1 := close_iff.mp hu.2
  have h2 := close_iff.mp hv.2
  rw [close_iff]
  omega

theorem all_quadrants (c : Corner) : ∃ q ∈ f.pts, sector p q = c := by
  have hq : Set.InjOn (sector p) (f.pts : Set P) :=
    fun _ hu _ hv => h.quadrant (h.near hu) (h.near hv)
  have he : f.pts.image (sector p) = univ := eq_univ_of_card _ (by
    rw [card_image_of_injOn hq,h.four]; decide)
  apply mem_image.mp
  rw [he]
  exact mem_univ _

theorem exhaust {q : P} (hq : a.Near S p q) : q ∈ f.pts := by
  obtain ⟨u,hu,he⟩ := h.all_quadrants (sector p q)
  rwa [← h.quadrant (h.near hu) hq he]

theorem four_test {z : P} (hv : valid z) (hc : close (27*a.r/2) z p) :
    a.r ≤ a.sig z f.w + a.sig z f.e + a.sig z f.s + a.sig z f.n := by
  have hh : a.Supply S z := by
    apply h.ht _ hv
    rw [close_iff] at hc ⊢
    have := a.hr
    omega
  have he : ∑ q ∈ f.pts, a.sig z q = ∑ q ∈ S, a.sig z q := by
    refine sum_subset (fun q hq => (h.near hq).1) ?_
    intro q hq h'
    exact le_antisymm (le_of_not_gt fun hs => h' (h.exhaust (a.nearby hq hc hs))) (a.sig_nn _ _)
  unfold Supply at hh
  rw [← he] at hh
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.distinct
  simpa [Frame.pts,h₁,h₂,h₃,h₄,h₅,h₆,add_assoc] using hh

end At
end Params
end Broadcast.Long
end
