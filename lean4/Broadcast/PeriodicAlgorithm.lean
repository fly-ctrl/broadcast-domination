import Broadcast.Rows
/-! Section 16. An executable, fully specified inverse for T(d,e).
The two-block tables use shell updates. The integer threshold search
is total and returns the least strength, including for large demands. -/
namespace Broadcast.Grid.Inverse

def query (m : Sheet) (d r t : ℕ) : Bool :=
  (List.range d).all fun i => decide (r≤recover d 1 d (read m i) t)

/-- Arguments follow the order modulus, slope, demand. -/
def minimum (d : ℕ) (e : ℤ) (r : ℕ) : ℕ :=
  let m := blocks d e
  Threshold.minimize (query m d r) (r+d)

variable {d t i r : ℕ} {e : ℤ}

theorem predict (hi : i<d) (e : ℤ) (t : ℕ) :
    recover d 1 d (read (blocks d e) i) t = rawSignal t (pattern d e) (receiver i) := by
  have hd : 0<d := by omega
  apply recover_eq hd (strip_axes ..) hd _ (fun _ h => block_spec hi e h)
  rw [cyclic_density hd e (by simp [hd])]
  simp [hd.ne']

theorem query_correct (hd : 0<d) (e : ℤ) (r t : ℕ) :
    query (blocks d e) d r t=true ↔ Covers t r (cyclic d e {0}) := by
  rw [phase_test hd]
  simp only [query,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [predict hi];rfl

theorem minimum_iff (hd : 0<d) (e : ℤ) (r t : ℕ) :
    minimum d e r ≤ t ↔ Covers t r (cyclic d e {0}) := by
  have hh : Threshold.Increasing (query (blocks d e) d r) := fun {_ _} hi hj =>
    (query_correct hd _ _ _).mpr (((query_correct hd _ _ _).mp hj).strength hi)
  have hb := (query_correct hd e r (r+d)).mpr (standard_high hd e r)
  exact (Threshold.least hh hb t).trans (query_correct hd e r t)

theorem inverse_strength (hd : 0<d) (e : ℤ) (r : ℕ) :
    IsLeast {t | Covers t r (cyclic d e {0})} (minimum d e r) ∧ minimum d e r ≤ r+d := by
  exact ⟨⟨(minimum_iff hd e r _).mp le_rfl,fun t ht => (minimum_iff hd e r t).mpr ht⟩,
    (minimum_iff hd e r _).mpr (standard_high hd e r)⟩

end Broadcast.Grid.Inverse
