import Broadcast.HermiteQuotient
/-! Executable quotient test of §32, with an endpoint collision test. -/
open Finset
namespace Broadcast.Grid.Hermite
open Inverse
variable {h : Code} {t r : ℕ} {q : Pt}

def offsets : ℕ → List Pt
  | 0 => edge 0
  | t+1 => edge (t+1) ++ offsets t

theorem offset_iff : q∈offsets t ↔ dist q 0≤t := by
  induction t with
  | zero => simp [offsets,edge_mem]
  | succ t ih => rw [offsets,List.mem_append,edge_mem,ih];omega

theorem offset_nodup (t : ℕ) : (offsets t).Nodup := by
  induction t with
  | zero => exact edge_nodup 0
  | succ t ih =>
    rw [offsets,List.nodup_append]
    refine ⟨edge_nodup _,ih,?_⟩
    rintro q hq x hl rfl
    have := edge_mem.mp hq
    have := offset_iff.mp hl
    omega

def amount (h : Code) (t : ℕ) (p : Pt) :=
  ((offsets t).map (deposit h t p)).sum

def check (h : Code) (t r : ℕ) :=
  (List.range h.a.toNat).all fun i =>
  (List.range h.g.toNat).all fun j => decide (r≤amount h t (i,j))

theorem amount_eq (h : Code) (t : ℕ) (p : Pt) :
    amount h t p=∑ q∈diamond 0 t, deposit h t p q := by
  rw [amount,←List.sum_toFinset _ (offset_nodup t)]
  have he : (offsets t).toFinset = diamond 0 t := by
    ext x
    simp only [List.mem_toFinset,offset_iff,mem_diamond]
  rw [he]

theorem check_iff (hh : Good h) :
    check h t r=true ↔ Covers t r (basis h) := by
  rw [cell_test hh]
  simp only [check,List.all_eq_true,List.mem_range,decide_eq_true_eq,amount_eq]
  constructor
  · intro hx p hp
    simp only [cell,mem_product,mem_Ico] at hp
    have hh := hx p.1.toNat (by omega) p.2.toNat (by omega)
    simpa only [Int.toNat_of_nonneg hp.1.1,Int.toNat_of_nonneg hp.2.1,Prod.mk.eta] using hh
  intro hx i hi j hj
  apply hx
  simp only [cell,mem_product,mem_Ico]
  omega

theorem test_generators {u v : Pt} (hd : det u v≠0) (t r : ℕ) :
    check (encode u v) t r=true ↔ Covers t r (coset 0 u v) := by
  rw [(encode_spec hd).2.1,check_iff (encode_spec hd).1]

theorem collisions :
    amount ⟨1,0,1⟩ 2 (0,0) = 6 ∧
    check ⟨1,0,1⟩ 2 6 = true ∧ check ⟨1,0,1⟩ 2 7 = false ∧
    check (encode (5,0) (2,-5)) 6 5 = false := by decide +kernel

end Broadcast.Grid.Hermite
