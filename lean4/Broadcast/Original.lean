import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.LiminfLimsup

/-! A second statement of the optimization problems, independent of the
proof library. Use a sum indexed by the towers themselves, a real-valued
signal in both models, sets of points, and literal cardinalities.
For minima we will use IsLeast on the sets of realized costs. -/
open Filter
open scoped ENNReal
noncomputable section
namespace Broadcast.Text

abbrev Z := ℤ × ℤ
abbrev R := ℝ × ℝ

def place (p : Z) : R := (p.1,p.2)
def signal (t : ℝ) (p q : R) : ℝ := max (t - (|p.1-q.1| + |p.2-q.2|)) 0

def total (t : ℕ) (T : Set Z) (p : Z) : ℝ :=
  ∑' q : T, signal t (place p) (place q.val)

def onGrid (t r : ℕ) (T : Set Z) : Prop := ∀ p, (r:ℝ) ≤ total t T p

def upper (T : Set Z) : ℝ :=
  limsup (fun n : ℕ =>
    (({p ∈ T | -(n:ℤ) ≤ p.1 ∧ p.1 < n ∧ -(n:ℤ) ≤ p.2 ∧ p.2 < n}).ncard : ℝ)
      / (4 * (n:ℝ)^2)) atTop

def gridValues (t r : ℕ) : Set ℝ := {d | ∃ T, onGrid t r T ∧ upper T=d}

def inPlane (t r : ℝ) (T : Set R) : Prop :=
  (∀ b : ℝ, {p ∈ T | |p.1|≤b ∧ |p.2|≤b}.Finite) ∧
  ∀ p, r ≤ ∑' q : T, signal t p q.val

def upperPlane (T : Set R) : ℝ≥0∞ :=
  limsup (fun n : ℝ => ENNReal.ofReal
    ((({p ∈ T | -n ≤ p.1 ∧ p.1 < n ∧ -n ≤ p.2 ∧ p.2 < n}).ncard : ℝ)
      / (4*n^2))) atTop

def planeValues (t r : ℝ) : Set ℝ≥0∞ := {d | ∃ T, inPlane t r T ∧ upperPlane T=d}

def board (m n : ℕ) : Set Z := {p | 0≤p.1 ∧ p.1<m ∧ 0≤p.2 ∧ p.2<n}
def boardCosts (m n : ℕ) : Set ℕ :=
  {k | ∃ T : Set Z, T ⊆ board m n ∧ T.ncard=k ∧ ∀ p∈board m n, 3≤total 3 T p}

def lines (n : ℕ) (T : Set Z) (f : Z → ℤ) (c : ℤ) : ℕ :=
  {p ∈ board n n | p∈T ∧ (n:ℤ) ∣ f p-c}.ncard

def torus (n : ℕ) (T : Set Z) : Prop :=
  (∀ p : Z, (p.1+n,p.2) ∈ T ↔ p ∈ T) ∧
  (∀ p : Z, (p.1,p.2+n) ∈ T ↔ p ∈ T) ∧
  ∃ k, ∀ c : ℤ,
    lines n T (fun p => p.1) c = k ∧ lines n T (fun p => p.2) c = k ∧
    lines n T (fun p => p.1+p.2) c = k ∧ lines n T (fun p => p.1-p.2) c = k

def translate (p u v : Z) : Set Z := {q | ∃ i j : ℤ, p + i • u + j • v = q}
def rankTwo (u v : Z) : Prop := u.1*v.2 ≠ u.2*v.1
def gridLattice (T : Set Z) : Prop := ∃ p u v, rankTwo u v ∧ T=translate p u v
def latticeValues (t r : ℕ) : Set ℝ := {d | ∃ T, gridLattice T ∧ onGrid t r T ∧ upper T=d}

def realLattice (T : Set R) : Prop :=
  ∃ p u v : R, u.1*v.2 ≠ u.2*v.1 ∧ T={q | ∃ i j : ℤ, p + i • u + j • v = q}

def realLatticeValues (t r : ℝ) : Set ℝ≥0∞ :=
  {d | ∃ T, realLattice T ∧ inPlane t r T ∧ upperPlane T=d}

def standard (l h : ℤ) : Set Z := {p | l ∣ p.1-h*p.2}
def standardValues (t r : ℕ) : Set ℝ :=
  {d | ∃ l h : ℤ, 0<l ∧ onGrid t r (standard l h) ∧ upper (standard l h)=d}

def closest (z : ℝ) (m x : ℤ) : Prop :=
  IsCoprime x m ∧ ∀ y : ℤ, IsCoprime y m → |z-x| ≤ |z-y|
def rounded (z : ℝ) (i : ℤ) : Prop := ∀ y : ℤ, |z-i| ≤ |z-y|

end Broadcast.Text
end
