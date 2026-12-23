import Broadcast.Masked
import Broadcast.Rank
import Broadcast.Balance4

/-! A compact checker for binary certificates. A branch supplies just
a coordinate and a pointer to its second child. Byte codes 0..168
mean branch, 169 means payment, 170..176 are symmetry cuts, and 174+j (j ≥ 3) is infeasibility at
receiver j (its shift is 6*j). No tree construction is trusted. -/
namespace Broadcast.Packed

def extract (m shift : ℕ) := (m >>> shift) &&& small
theorem ext_small (m s : ℕ) : extract m s ≼ₘ small := below_right _ _

def Scale.income (a : Scale) (m : ℕ) : List Row → ℕ
  | [] => 0
  | d::L =>
    let y := extract m d.pos
    a.fee d y (sig y) + a.income m L

structure Problem where
  a : Scale
  rows : List Row
  target : ℕ
  keep : ℕ → Bool

namespace Problem
variable (P : Problem)

def Valid := P.a.Valid ∧ P.a.Review P.rows ∧ Layout P.rows
def Good (m : ℕ) := m.testBit 504 = true ∧
  ∀ d ∈ P.rows, P.a.r ≤ sig (extract m d.pos)
def Goal (m : ℕ) (D C : List Gate) :=
  P.target + cash m D ≤ P.a.income m P.rows + cash m C ∧
  (P.target + cash m D = P.a.income m P.rows + cash m C → P.keep m = true)

def Proves (l u : ℕ) (D C : List Gate) :=
  P.Valid → ∀ m, l ≼ₘ m → m ≼ₘ u → Canon m → P.Good m → P.Goal m D C

theorem income_mono (hv : P.Valid) {l m : ℕ} (hl : l ≼ₘ m) (h₀ : l.testBit 504 = true)
    (R : List Row) (hR : ∀ d ∈ R, d ∈ P.rows) :
    P.a.income l R ≤ P.a.income m R := by
  induction R with
  | nil => exact le_rfl
  | cons d R ih =>
    have hd := hR d (List.mem_cons_self ..)
    have hpos := List.all_eq_true.mp hv.2.2.2.1 _ hd
    simp only [Bool.and_eq_true,beq_iff_eq] at hpos
    have hi : (extract l d.pos).testBit d.id = true := by
      have hmem : d.id ∈ localIDs := hv.2.2.1 ▸ List.mem_map_of_mem hd
      have ht := (test_word _ _).mpr hmem
      rw [small_ids] at ht
      simp [extract,Nat.testBit_shiftRight,hpos.2,h₀,ht]
    rw [Scale.income,Scale.income]
    exact Nat.add_le_add (Scale.fee_mono hv.1 hv.2.1 hd (hl.shift d.pos small)
      (ext_small _ _) hi) (ih fun _ h => hR _ (List.mem_cons_of_mem _ h))

def leaf (l u : ℕ) (D C : List Gate) : Bool :=
  let g := P.target + maxCost D
  let bound := P.a.income l P.rows + forced l u C
  l.testBit 504 && (g < bound || (g == bound && l == u && P.keep l))

theorem terminal {l u : ℕ} {D C : List Gate} (h : P.leaf l u D C = true) :
    P.Proves l u D C := by
  intro hv m hl hu _ _
  have h₁ := cash_le m D
  have h₂ := cash_ge hl hu C
  simp only [leaf,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have h₃ := P.income_mono hv hl h.1 P.rows (by simp)
  refine ⟨by omega,?_⟩
  intro he
  have h₄ := h.2.resolve_left (by omega)
  have ha : m = l := Below.eq (h₄.1.2.symm ▸ hu) hl
  rw [ha]; exact h₄.2

def impossible (u j : ℕ) : Bool :=
  sig (extract u (6*j)) < P.a.r && P.rows.any (fun d => d.pos == 6*j)

theorem eliminate {l u j : ℕ} {D C : List Gate} (h : P.impossible u j = true) :
    P.Proves l u D C := by
  intro _ m _ hu _ hg
  simp only [impossible,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at h
  obtain ⟨hh,d,hd,he⟩ := h
  have hs := hg.2 d hd
  rw [he] at hs
  exact False.elim (hh.not_ge (hs.trans (sig_le (hu.shift _ small) (ext_small _ _))))

theorem prune {l u : ℕ} {D C : List Gate}
    (h : P.Proves l u (trim l u D) (trim l u C)) : P.Proves l u D C := by
  intro hv m hl hu hc hg
  have he := h hv m hl hu hc hg
  rwa [Goal,cash_trim hl hu,cash_trim hl hu] at he

theorem glue {l u : ℕ} {D C : List Gate} (i : ℕ)
    (h₀ : P.Proves l (u ^^^ 2^i) D C) (h₁ : P.Proves (l ||| 2^i) u D C) :
    P.Proves l u D C := by
  intro hv m hl hu hc hg
  cases he : m.testBit i
  · exact h₀ hv m hl (hu.remove he) hc hg
  · exact h₁ hv m (hl.add_one he) hu hc hg

end Problem
end Broadcast.Packed
