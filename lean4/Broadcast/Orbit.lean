import Broadcast.Exchange
import Broadcast.Gates

/-! Reduction to a canonical representative by strict descent.
The proof uses the two generator checks, without requiring any
assertion about the size of an orbit. -/
namespace Broadcast.Packed

inductive Reach (m : ℕ) : ℕ → Prop
  | same : Reach m m
  | next {n l : ℕ} : Reach m n → (Rel m1.wires n l ∨ Rel m2.wires n l) → l ≼ₘ big → Reach m l

theorem Reach.trans {m n l : ℕ} (h : Reach m n) (g : Reach n l) : Reach m l := by
  induction g with
  | same => exact h
  | next _ hs hb ih => exact ih.next hs hb

def Generated (f : Motion) :=
  ∀ m, ∃ n, n ≼ₘ big ∧ Rel f.wires m n ∧ Reach m n

theorem full_of_mem {f : Motion} (h : f ∈ motions) : Full f.wires big := by
  have he := beq_iff_eq.mp (List.all_eq_true.mp fixed_order f h)
  rw [Full,he]
  decide +kernel

theorem gen1 : Generated m1 := by
  have h := full_of_mem (f := m1) (by simp [motions])
  exact fun m => ⟨_,h.sub m,move_rel m h.1,.next .same (.inl (move_rel m h.1)) (h.sub m)⟩

theorem gen2 : Generated m2 := by
  have h := full_of_mem (f := m2) (by simp [motions])
  exact fun m => ⟨_,h.sub m,move_rel m h.1,.next .same (.inr (move_rel m h.1)) (h.sub m)⟩

theorem Generated.comp {a b c : Motion} (ha : Generated a) (hb : Generated b)
    (hc : composite a.wires b.wires c.wires = true) : Generated c := by
  intro m
  obtain ⟨n,_,hn,h⟩ := ha m
  obtain ⟨l,hl,he,h'⟩ := hb n
  exact ⟨l,hl,hn.comp he hc,h.trans h'⟩

set_option maxHeartbeats 2000000 in
theorem all_generated {f : Motion} (h : f ∈ motions) : Generated f := by
  have h₃ : Generated m3 := gen2.comp gen1 (by decide +kernel)
  have h₄ : Generated m4 := gen1.comp h₃ (by decide +kernel)
  have h₅ : Generated m5 := h₄.comp gen1 (by decide +kernel)
  have h₆ : Generated m6 := h₄.comp gen2 (by decide +kernel)
  have h₇ : Generated m7 := h₆.comp gen1 (by decide +kernel)
  simp only [motions,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [gen1,gen2,h₃,h₄,h₅,h₆,h₇]

theorem normalize (m : ℕ) (h : m ≼ₘ big) :
    ∃ n, n ≼ₘ big ∧ Canon n ∧ Reach m n := by
  by_cases hc : Canon m
  · exact ⟨m,h,hc,.same⟩
  unfold Canon at hc
  push Not at hc
  obtain ⟨f,hf,hlt⟩ := hc
  obtain ⟨n,hn,he,hr⟩ := all_generated hf m
  have hi := he.rank
  rw [beq_iff_eq.mp (List.all_eq_true.mp fixed_order _ hf)] at hi
  have hle := hi.trans_lt hlt
  obtain ⟨l,hl,hc,h'⟩ := normalize n hn
  exact ⟨l,hl,hc,hr.trans h'⟩
termination_by penalty m order6

namespace Problem

def Stable (P : Problem) (D C : List Gate) (f : Motion) :=
  ∀ m n, Rel f.wires m n → P.Good m →
    P.Good n ∧ P.a.income n P.rows = P.a.income m P.rows ∧ cash n D = cash m D ∧ cash n C = cash m C

theorem stable {P : Problem} {D C : List Gate} {f : Motion} (hl : Layout P.rows)
    (hf : f.Standard ∧ Full f.wires big ∧ Mirror f.wires) (hp : f.Pairs P.rows)
    (hd : GateTest f.wires D) (hc : GateTest f.wires C) : P.Stable D C f := by
  intro m n h hg
  obtain ⟨hn,he⟩ := Motion.preserve hf.1 h hl hp hg
  exact ⟨hn,he,hd.invariant h hf.2.1 hf.2.2,hc.invariant h hf.2.1 hf.2.2⟩

def Tight (P : Problem) (m : ℕ) := ∃ n, n ≼ₘ big ∧ Reach m n ∧ P.keep n = true

def Universal (P : Problem) (D C : List Gate) :=
  ∀ m, m ≼ₘ big → P.Good m →
    P.target + cash m D ≤ P.a.income m P.rows + cash m C ∧
    (P.target + cash m D = P.a.income m P.rows + cash m C → P.Tight m)

theorem universal {P : Problem} {D C : List Gate}
    (hv : P.Valid) (h : P.Proves origin big D C) (h₁ : P.Stable D C m1)
    (h₂ : P.Stable D C m2) : P.Universal D C := by
  intro m hm hg
  obtain ⟨n,hn,hc,hr⟩ := normalize m hm
  have hs : P.Good n ∧ P.a.income n P.rows = P.a.income m P.rows ∧
      cash n D = cash m D ∧ cash n C = cash m C := by
    clear hn hc
    induction hr with
    | same => exact ⟨hg,rfl,rfl,rfl⟩
    | @next u v _ he _ ih =>
      obtain ⟨ho,ha,hb,hd⟩ := he.elim (fun hh => h₁ u v hh ih.1) (fun hh => h₂ u v hh ih.1)
      exact ⟨ho,ha.trans ih.2.1,hb.trans ih.2.2.1,hd.trans ih.2.2.2⟩
  have hl : origin ≼ₘ n := by
    rw [show origin = 2^504 by decide +kernel,single_sub]; exact hs.1.1
  have he := h hv n hl hn hc hs.1
  rw [Goal,hs.2.1,hs.2.2.1,hs.2.2.2] at he
  exact ⟨he.1,fun eq => ⟨n,hn,hr,he.2 eq⟩⟩

end Problem
end Broadcast.Packed
