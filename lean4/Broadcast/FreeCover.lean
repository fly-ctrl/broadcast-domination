import Broadcast.PairForm
/-! Coverage with arbitrary bits. The finite tests are sufficient
witnesses only; no assumption that all contributing towers were counted. -/
open Finset
namespace Broadcast.Grid

theorem by_offsets {p : Pt} {T : Set Pt} {t r : ℕ} (D : Finset Pt) (f : Pt → Bool)
    (h : r ≤ ∑ d ∈ D, if f d then power t 0 d else 0)
    (good : ∀ d, f d=true → p+d ∈ T) :
    ∃ s : Finset Pt, (∀ q ∈ s, q ∈ T) ∧ r ≤ ∑ q ∈ s, power t p q := by
  refine ⟨(D.filter (fun d => f d)).image (p+·),?_,?_⟩
  · intro q hq
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
    exact good _ (mem_filter.mp hd).2
  · rw [sum_image (fun _ _ _ _ he => add_left_cancel he),sum_filter]
    exact h.trans_eq (sum_congr rfl (fun d _ => by simp [power,dist]))

def chainTest (v : Fin 5) (a c : Fin 2) (d : Pt) :=
  let z : ℤ := v.val + (d.1-d.2)
  decide ((z=0 ∧ d.1%2=a.val) ∨ (z=5 ∧ d.1%2=c.val))

set_option maxHeartbeats 2300000 in
theorem chain_tests : ∀ v a c, 4 ≤ ∑ d ∈ Packed.vicinity,
    if chainTest v a c d then power 4 0 d else 0 := by decide +kernel

theorem chain_cover (h : ℤ → Bool) : Covers 4 4 (chain h) := by
  intro p
  let i := (p.1-p.2)/5
  let v : Fin 5 := ⟨((p.1-p.2)%5).toNat,by omega⟩
  let a : Fin 2 := ⟨((digit (h i)-p.1)%2).toNat,by omega⟩
  let c : Fin 2 := ⟨((digit (h (i+1))-p.1)%2).toNat,by omega⟩
  apply by_offsets _ _ (chain_tests v a c)
  intro d hd
  simp only [chainTest,decide_eq_true_eq] at hd
  have hv : (v.val:ℤ)=p.1-p.2-5*i := by dsimp [v,i];omega
  have ha : (a.val:ℤ)=(digit (h i)-p.1)%2 := by dsimp [a];omega
  have hc : (c.val:ℤ)=(digit (h (i+1))-p.1)%2 := by dsimp [c];omega
  rcases hd with hd|hd
  · have := digit_bounds (h i)
    exact ⟨i,by simp;omega,by simp;omega⟩
  · have := digit_bounds (h (i+1))
    exact ⟨i+1,by simp;omega,by simp;omega⟩

/-- Use the central pair, only the upper level of the preceding pair,
and the next pair. Offset -4 cannot contribute to levels 0, 1 or 2. -/
def pairTest (v u : Fin 3) (e f : Bool) (d : Pt) :=
  let z : ℤ := v.val+(d.1+d.2)
  let w : ℤ := u.val+d.1
  decide ((z= -2 ∧ w%3=(1-digit e)%3) ∨
    (z= -1 ∧ w%3=(-digit e)%3) ∨ (z=1 ∧ w%3=digit e%3) ∨
    (z=2 ∧ w%3=(digit e-1)%3) ∨ (z=4 ∧ w%3=(digit e+2*digit f-1)%3))

set_option maxHeartbeats 3200000 in
theorem pair_tests : ∀ v u e f, 4 ≤ ∑ d ∈ near2,
    if pairTest v u e f d then power 3 0 d else 0 := by decide +kernel

set_option maxHeartbeats 1400000 in
theorem pairs_cover {h : ℤ → Bool} {a : ℤ → ℤ} (ha : Phases h a) :
    Covers 3 4 (pairs h a) := by
  intro p
  let i := (p.1+p.2)/3
  let v : Fin 3 := ⟨((p.1+p.2)%3).toNat,by omega⟩
  let u : Fin 3 := ⟨((p.1-a i)%3).toNat,by omega⟩
  apply by_offsets _ _ (pair_tests v u (h i) (h (i+1)))
  intro d hd
  simp only [pairTest,decide_eq_true_eq] at hd
  have hv : (v.val:ℤ)=p.1+p.2-3*i := by dsimp [v,i];omega
  have hu : (u.val:ℤ)=(p.1-a i)%3 := by dsimp [u];omega
  have hp := ha (i-1)
  rw [sub_add_cancel] at hp
  have hq := ha i
  rcases hd with hd|hd|hd|hd|hd
  · exact ⟨i-1,Or.inr ⟨by simp;omega,by simp;omega⟩⟩
  · exact ⟨i,Or.inl ⟨by simp;omega,by simp;omega⟩⟩
  · exact ⟨i,Or.inr ⟨by simp;omega,by simp;omega⟩⟩
  · exact ⟨i+1,Or.inl ⟨by simp;omega,by simp;omega⟩⟩
  · exact ⟨i+1,Or.inr ⟨by simp;omega,by simp;omega⟩⟩

end Broadcast.Grid
