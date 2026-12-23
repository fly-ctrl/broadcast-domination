import Broadcast.ShellTable
/-! An executable table. The invariant covers the growing bin counts,
the most recent row, and every earlier row at every residue. -/
namespace Broadcast.Grid.Inverse
variable {d t i j : ℕ} {e : ℤ}
abbrev Row := Array ℕ
abbrev Sheet := Array Row

structure State where
  bins : Row
  last : Row
  sheet : Sheet

def init (d : ℕ) : State :=
  let z := Array.replicate d 0
  ⟨z,z,#[z]⟩

def update (d : ℕ) (e : ℤ) (t : ℕ) (s : State) : State :=
  let c := (edge t).foldl (bump d e) s.bins
  let v := Array.zipWith (·+·) s.last c
  ⟨c,v,s.sheet.push v⟩

def run (d : ℕ) (e : ℤ) : ℕ → State
  | 0 => init d
  | t+1 => update d e t (run d e t)

def blocks (d : ℕ) (e : ℤ) : Sheet := (run d e (2*d-1)).sheet

structure RowSpec (d : ℕ) (a : Row) (f : ℕ → ℕ) : Prop where
  size : a.size=d
  read : ∀ i (_hi : i<d) (ha : i<a.size), a[i]=f i

structure Good (d : ℕ) (e : ℤ) (t : ℕ) (s : State) : Prop where
  bins : RowSpec d s.bins (fun i => tally d e i t)
  last : RowSpec d s.last (fun i => light d e i t)
  len : s.sheet.size=t+1
  rows : ∀ u (_hu : u≤t) (ha : u<s.sheet.size), RowSpec d s.sheet[u] (fun i => light d e i u)

theorem initial (d : ℕ) (e : ℤ) : Good d e 0 (init d) := by
  have h (f : ℕ → ℕ) (hf : ∀ i, i<d → f i=0) : RowSpec d (Array.replicate d 0) f :=
    ⟨by simp,fun i hi ha => by rw [Array.getElem_replicate,hf i hi]⟩
  refine ⟨h _ (fun _ hi => (start hi e).2),h _ (fun _ hi => (start hi e).1),rfl,?_⟩
  intro u hu ha
  obtain rfl : u=0 := by omega
  exact h _ (fun _ hi => (start hi e).1)

theorem Good.next {s : State} (h : Good d e t s) : Good d e (t+1) (update d e t s) := by
  let c := (edge t).foldl (bump d e) s.bins
  let v := Array.zipWith (·+·) s.last c
  obtain ⟨hs,hr⟩ := step_bins s.bins (edge t) d e
  have hc : RowSpec d c (fun i => tally d e i (t+1)) := by
    refine ⟨hs.trans h.bins.size,?_⟩
    intro i hi ha
    have hu : i<s.bins.size := by rw [h.bins.size]; exact hi
    exact (hr i hu ha).trans ((congrArg (· + _) (h.bins.read i hi hu)).trans (tally_next ..).symm)
  have hv : RowSpec d v (fun i => light d e i (t+1)) := by
    refine ⟨by unfold v;rw [Array.size_zipWith,h.last.size,hc.size,min_self],?_⟩
    intro i hi ha
    unfold v at ha ⊢
    rw [Array.getElem_zipWith,h.last.read i hi,hc.read i hi,accumulate hi]
  refine ⟨hc,hv,by simp [update,h.len],?_⟩
  intro u hu ha
  change u<(s.sheet.push v).size at ha
  change RowSpec d (s.sheet.push v)[u] _
  rw [Array.getElem_push]
  split
  · next hh => exact h.rows u (by rw [h.len] at hh;omega) hh
  · next hh =>
      have he : u=t+1 := by rw [h.len] at hh;omega
      rwa [he]

theorem run_good (d : ℕ) (e : ℤ) (t : ℕ) : Good d e t (run d e t) := by
  induction t with
  | zero => exact initial ..
  | succ t ih => exact ih.next

def read (m : Sheet) (i t : ℕ) : ℕ :=
  ((m[t]?.getD #[])[i]?).getD 0

theorem block_spec (hi : i<d) (e : ℤ) (ht : t<2*d) :
    read (blocks d e) i t=light d e i t := by
  have h := run_good d e (2*d-1)
  have hu : t<(blocks d e).size := by rw [blocks,h.len];omega
  have hs : RowSpec d (blocks d e)[t] (fun j => light d e j t) :=
    h.rows t (by omega) hu
  have ha : i<(blocks d e)[t].size := by rw [hs.size];exact hi
  rw [read,Array.getElem?_eq_getElem hu,Option.getD_some,
    Array.getElem?_eq_getElem ha,Option.getD_some]
  exact hs.read i hi ha

end Broadcast.Grid.Inverse
