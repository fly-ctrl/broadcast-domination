import Broadcast.SearchTrace
import Broadcast.PeriodicAlgorithm
/-! §16. Count the initial row entries, column visits in the shell
builder, increments in its fold, and output entries of row additions.
For search, charge every phase of every predicate call, even if an
earlier failure would already allow a short circuit. -/
open Finset
namespace Broadcast.Grid.Inverse
variable {d n : ℕ}

def counted (d : ℕ) (e : ℤ) : ℕ → State × ℕ
  | 0 => (init d,d)
  | t+1 =>
    let prev := counted d e t
    let s := update d e t prev.1
    (s,prev.2 + (List.range (2*t+1)).length + (edge t).length + s.last.size)

theorem counted_eq (d : ℕ) (e : ℤ) (t : ℕ) : (counted d e t).1=run d e t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [counted,ih,run]

theorem counted_steps (d : ℕ) (e : ℤ) (t : ℕ) :
    (counted d e (t+1)).2 = d*(t+2)+(t+1)^2+1+2*(t+1)*t := by
  have next (u : ℕ) : (counted d e (u+1)).2 =
      (counted d e u).2 + (2*u+1) + (if u=0 then 1 else 4*u) + d := by
    rw [counted]
    dsimp only
    rw [counted_eq,edge_size,List.length_range,←run,(run_good d e (u+1)).last.size]
  induction t with
  | zero =>
    rw [next,if_pos rfl,counted]
    dsimp only
    ring
  | succ t ih =>
    rw [next,if_neg (by omega),ih]
    ring

def records (m : Sheet) := ∑ i : Fin m.size, m[i].size

theorem block_records (hd : 0<d) (e : ℤ) : records (blocks d e) = 2*d^2 := by
  have hh := run_good d e (2*d-1)
  have hs : (blocks d e).size = 2*d := by rw [blocks,hh.len];omega
  have hr (i : Fin (blocks d e).size) : (blocks d e)[i].size=d :=
    (hh.rows i (by have := i.isLt;omega) i.isLt).size
  simp only [records,hr,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,hs]
  ring

def searchTrace (d : ℕ) (e : ℤ) (r : ℕ) :=
  Threshold.traced (query (blocks d e) d r) (r+d)

def phaseVisits (d : ℕ) (trace : List ℕ) :=
  (trace.flatMap fun _ => List.range d).length

theorem phase_count (d : ℕ) (trace : List ℕ) : phaseVisits d trace = d*trace.length := by
  unfold phaseVisits
  induction trace with
  | nil => simp
  | cons x xs ih => rw [List.flatMap_cons,List.length_append,List.length_range,ih,List.length_cons];ring

theorem inverse_cost (hd : 0<d) (e : ℤ) (r : ℕ) :
    let q := searchTrace d e r
    IsLeast {t | Covers t r (cyclic d e {0})} q.1 ∧
    records (blocks d e) = 2*d^2 ∧
    (counted d e (2*d-1)).2 + 16*d = 14*d^2+6 ∧
    phaseVisits d q.2 ≤ d*(2*Nat.clog 2 (r+d)+2) := by
  obtain ⟨he,hl⟩ := Threshold.traced_bound (query (blocks d e) d r) (r+d)
  have hf : (searchTrace d e r).1=minimum d e r := he
  refine ⟨hf.symm ▸ (inverse_strength hd e r).1,block_records hd e,?_,?_⟩
  · obtain ⟨n,hn⟩ : ∃ n, d=n+1 := ⟨d-1,by omega⟩
    subst d
    rw [show 2*(n+1)-1=2*n+1 by omega,counted_steps]
    ring
  rw [phase_count]
  exact Nat.mul_le_mul_left d hl

end Broadcast.Grid.Inverse
