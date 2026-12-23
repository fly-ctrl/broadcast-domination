import Broadcast.PeriodicAlgorithm
import Broadcast.ExactI
/-! Extract an actual optimal modulus and slope from Theorem I.
The finite slope test uses a single row of the shell recurrence at
strength t. Correctness does not require the paper's Python program. -/
namespace Broadcast.Grid.Index
open Inverse
variable {t r d k : ℕ}

def passes (t r d k : ℕ) : Bool :=
  let v := (run d k t).last
  (List.range d).all fun i => decide (r ≤ v[i]?.getD 0)

def modulus (t r : ℕ) := (target t r).toNat / 2

def slope (t r : ℕ) : ℕ :=
  let d := modulus t r
  ((List.range d).find? (passes t r d)).getD 0

def optimalPattern (t r : ℕ) := (modulus t r,slope t r)

theorem passes_spec (hd : 0 < d) (k : ℕ) :
    passes t r d k=true ↔ Covers t r (cyclic d k {0}) := by
  rw [phase_test hd]
  simp only [passes,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have hv := (run_good d k t).last
  have hx : i<(run d k t).last.size := by rwa [hv.size]
  rw [Array.getElem?_eq_getElem hx,Option.getD_some,hv.read i hi]

theorem slope_normal (hd : 0<d) (a : ℤ) :
    ∃ k : ℕ, k<d ∧ cyclic d k {0} = cyclic d a {0} := by
  have hb := Int.emod_nonneg a (show (d:ℤ)≠0 by omega)
  have hc := Int.emod_lt_of_pos a (show (0:ℤ)<d by omega)
  refine ⟨(a%d).toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg hb]
  ext p
  have he : res d (a%d) p=res d a p := by
    unfold res
    rw [Int.sub_emod,Int.sub_emod p.1 (a*p.2),
        Int.mul_emod _ p.2,Int.mul_emod a p.2,Int.emod_emod]
  simp only [cyclic,Set.mem_ofPred_eq,he]

theorem modulus_spec (h : Range t r) :
    0 < modulus t r ∧ target t r = (2:ℤ)*modulus t r ∧
    ∃ k, k<modulus t r ∧ passes t r (modulus t r) k=true := by
  obtain ⟨_,⟨d,a,hd,rfl⟩,hc,he⟩ := attain_I h
  have ht := h.target_pos
  rw [cyclic_density hd a (by simp [hd]),Finset.card_singleton,Nat.cast_one,
      div_eq_div_iff (by positivity) (by positivity),one_mul] at he
  have hz : target t r = (2:ℤ)*d := by exact_mod_cast he
  have hm : modulus t r = d := by unfold modulus;omega
  obtain ⟨k,hk,hq⟩ := slope_normal hd a
  rw [hm]
  refine ⟨hd,hz,k,hk,(passes_spec hd k).mpr ?_⟩
  rwa [hq]

theorem slope_spec (h : Range t r) :
    slope t r < modulus t r ∧ Covers t r (cyclic (modulus t r) (slope t r) {0}) := by
  obtain ⟨hd,_,i,hi,hp⟩ := modulus_spec h
  unfold slope
  dsimp only
  cases hn : (List.range (modulus t r)).find? (passes t r (modulus t r)) with
  | none => exact False.elim ((List.find?_eq_none.mp hn i (List.mem_range.mpr hi)) hp)
  | some k =>
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hn),
      (passes_spec hd k).mp (List.find?_some hn)⟩

theorem optimalPattern_correct (h : Range t r) :
    let (l,a) := optimalPattern t r
    0<l ∧ a<l ∧ Covers t r (cyclic l a {0}) ∧
    density (cyclic l a {0}) = deltaStandard t r ∧
    ∀ (d : ℕ) (b : ℤ), 0<d → Covers t r (cyclic d b {0}) → d ≤ l := by
  obtain ⟨hd,he,_⟩ := modulus_spec h
  obtain ⟨hs,hc⟩ := slope_spec h
  have hz : (2:ℝ)/(target t r:ℝ)=1/(modulus t r:ℝ) := by
    rw [he,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast];ring
  refine ⟨hd,hs,hc,?_,?_⟩
  · rcases h with ⟨ht,hr,hrt⟩
    rw [exact_I ht hr hrt,hz,cyclic_density hd _ (by simp [hd])]
    simp
  · intro m b hm hb
    have hh := necessary_I h ⟨m,b,hm,rfl⟩ hb
    rw [hz,cyclic_density hm b (by simp [hm]),Finset.card_singleton,Nat.cast_one,
        one_div_le_one_div (by positivity) (by positivity)] at hh
    exact_mod_cast hh

end Broadcast.Grid.Index
