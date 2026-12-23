import Broadcast.Peel
/-! The two extreme slices in the diagonal direction. A bounded
array annihilated by a second difference is constant along its step. -/
open Finset
noncomputable section
namespace Broadcast.Raw
open Grid

def diag : Pt := (-1,-1)
def up (i : ℤ) : Pt := (0,i)
def row (f : Image) (m : ℕ) (p : Pt) := ∑ i ∈ range m, f (p+i • diag)

theorem advance (f : Image) (m : ℕ) (p : Pt) :
    row f m (p+diag) - row f m p = f (p+m • diag)-f p := by
  induction m with
  | zero => simp [row]
  | succ m ih =>
    rw [row,row,sum_range_succ,sum_range_succ,← row,← row,add_smul,one_smul]
    rw [show p+diag+m • diag = p+(m • diag+diag) by abel]
    omega

theorem stop {k : ℕ} {f : Image} (hf : Small f) (p : Pt)
    (h : ∀ i : ℕ, row f (k+1) (p+i • diag) = 0)
    (h' : ∀ i : ℕ, row f (k+1) (p+i • diag+up 1) + 2*row f k (p+i • diag) = 0) :
    f p = 0 := by
  let g (i : ℕ) := f (p+i • diag)
  let w (i : ℕ) := p+i • diag+up 1
  have per (i : ℕ) : g (i+(k+1)) = g i := by
    have he := advance f (k+1) (p+i • diag)
    rw [h,show p+i • diag+diag = p+(i+1) • diag by rw [add_smul,one_smul,add_assoc],h,
      add_assoc,← add_smul] at he
    exact (sub_eq_zero.mp he.symm)
  have eq (i : ℕ) : row f (k+1) (w i) = 2*g (i+k) := by
    have hh := h i
    rw [row,sum_range_succ,← row,add_assoc,← add_smul] at hh
    have hh' := h' i
    unfold w g
    omega
  have eq' (i : ℕ) :
      diff ((k+1) • diag) f (w i) = 2*g (i+1+k) - 2*g (i+k) := by
    have he := advance f (k+1) (w i)
    rw [show w i+diag = w (i+1) by unfold w; rw [add_smul,one_smul]; abel,eq,eq] at he
    exact he.symm
  have many (i j : ℕ) : g (i+j*(k+1)) = g i := by
    induction j with
    | zero => simp
    | succ j ih => rw [add_mul,one_mul,← add_assoc,per,ih]
  have zero (i : ℕ) : 2*g (i+1+k) - 2*g (i+k) = 0 := by
    apply constant_step (u := (k+1) • diag) (x := w i) hf
    intro j
    rw [show w i+j • ((k+1) • diag) = w (i+j*(k+1)) by unfold w; rw [add_smul i,mul_smul]; abel,
      eq',show i+j*(k+1)+1+k = i+1+k+j*(k+1) by omega,
      show i+j*(k+1)+k = i+k+j*(k+1) by omega,many,many]
  have same (i : ℕ) : g (i+k) = g k := by
    induction i with
    | zero => simp
    | succ i ih => have := zero i; omega
  have every (i : ℕ) : g i = g k := by
    rw [← per i,show i+(k+1) = i+1+k by omega,same]
  have he : ∑ i ∈ range (k+1), g i = 0 := by simpa [row,g] using h 0
  simp_rw [every] at he
  rw [sum_const,card_range,nsmul_eq_mul] at he
  have hv := (mul_eq_zero.mp he).resolve_left (by positivity)
  simpa [g,hv] using (every 0).trans hv

theorem rad {k : ℕ} {v : Pt} :
    v ∈ radius (k+1) ↔ v.1.natAbs+v.2.natAbs ≤ k := by simp [radius,Grid.dist]

theorem key (k : ℕ) (v : Pt) : kernel (k+1) v = k+1-(v.1.natAbs+v.2.natAbs) := by
  simp [kernel,power,Grid.dist]

def layer (k d : ℕ) := (radius (k+1)).filter fun v => v.2-v.1 = (d:ℤ)

theorem face {k d : ℕ} (h : d ≤ k) (h' : k ≤ d+1) (f : Image) (x : Pt) :
    ∑ v ∈ layer k d, (kernel (k+1) v:ℤ)*f (x+v) =
      (↑(k+1-d:ℕ):ℤ)*row f (d+1) (x+up d) := by
  rw [row,mul_sum]
  symm
  refine sum_bij (fun i _ => up d+i • diag) ?_ ?_ ?_ ?_
  · intro i hi
    rw [layer,mem_filter,rad]
    rw [mem_range] at hi
    simp only [up,diag,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
    simp
    omega
  · intro i _ j _ he
    have := congrArg Prod.fst he
    simpa [up,diag] using this
  · intro v hv
    rw [layer,mem_filter,rad] at hv
    refine ⟨v.1.natAbs,mem_range.mpr (by omega),?_⟩
    ext <;> simp [up,diag,abs_eq_max_neg] <;> omega
  · intro i hi
    rw [mem_range] at hi
    rw [key,← add_assoc]
    congr 2
    simp [up,diag]
    omega

end Broadcast.Raw
end
