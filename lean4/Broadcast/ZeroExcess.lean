import Broadcast.Receipts
/-! Exact counting at an infimum. Failure of a finite family of
equality constraints would give a uniform positive improvement.
Compactness of the product of two-point spaces finishes the proof. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid
variable {t k r n : ℕ} {T : Set Pt} {F : Finset Pt}

def PerfectSignal (t k r : ℕ) (T : Set Pt) := ∀ p, receipt t k T p=r

theorem mass_pos (hk : 0<k) (h : k≤t) : 0<mass t k := by
  have e := mass_formula h
  have hu : (0:ℝ)<mass t k := by rw [e]; positivity
  exact_mod_cast hu

theorem empty_pattern_forces {L : ℕ} (hL : F.card=L)
    (hn : 0<n) (hp : Repeats n T) (hv : Covers t r T) (h : k≤t) (hk : r≤k ∨ t≤k)
    (he : ¬∃ S : Set Pt, ∀ p∈F, receipt t k S p=r) :
    (box n).card*(L*r+1) ≤ L*((sites T n).card*mass t k) := by
  have hx (x : Pt) : L*r+1 ≤ ∑ p∈F, receipt t k T (x+p) := by
    rw [←hL,←sum_const_nat (s:=F) (f:=fun _ => r) (m:=r) (fun _ _ => rfl)]
    apply Nat.succ_le_of_lt
    have hge (p : Pt) := (receipt_iff hk).mp hv (x+p)
    apply sum_lt_sum (fun p _ => hge p)
    by_contra! hn'
    apply he
    refine ⟨{z | x+z ∈ T},fun p hp => ?_⟩
    refine Eq.trans ?_ (le_antisymm (hn' p hp) (hge p))
    apply sum_congr rfl
    intro d _
    rw [add_assoc x]
    exact congrArg (fun a : ℕ => min k (Raw.kernel t d)*a) (bit_eq.mpr Iff.rfl)
  have hh := sum_le_sum (s:=box n) (fun x _ => hx x)
  rw [sum_comm (s:=box n) (t:=F),sum_const_nat (m:=L*r+1) (fun _ _ => rfl)] at hh
  simp_rw [sum_shift hn (receipt t k T) (receipt_period hp _ _),receipt_total hn hp h] at hh
  rwa [sum_const_nat (m:=(sites T n).card*mass t k) (fun _ _ => rfl),hL] at hh

theorem gap_if_empty (h : k≤t) (hk : r≤k ∨ t≤k) (hpos : 0<k)
    (hv : Covers t r T) (he : ¬∃ S : Set Pt, ∀ p∈F, receipt t k S p=r) :
    (r:ℝ)/mass t k < delta t r := by
  have hf : 0<F.card := by
    by_contra! hn
    have hh : F=∅ := card_eq_zero.mp (by omega)
    exact he ⟨∅,by simp [hh]⟩
  have hm := mass_pos hpos h
  apply lt_of_lt_of_le (b:=((F.card:ℝ)*r+1)/(F.card*mass t k))
  · rw [lt_div_iff₀ (by positivity)]
    field_simp
    linarith
  · apply le_delta hv
    intro U hu
    apply from_periodic hu
    intro n hn S hs hc
    have hh := empty_pattern_forces rfl hn hs hc h hk he
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (_+1),mul_comm ((sites S n).card:ℝ),
      mul_assoc,mul_comm (mass t k:ℝ)]
    exact_mod_cast hh

def chosenSet (b : Pt → Bool) := {p | b p=true}

theorem receipt_closed (t k r : ℕ) (p : Pt) :
    IsClosed {b : Pt → Bool | receipt t k (chosenSet b) p=r} := by
  apply isClosed_eq _ continuous_const
  unfold receipt
  apply continuous_finsetSum
  intro d _
  apply continuous_const.mul
  have he : (fun b : Pt → Bool => bit (chosenSet b) (p+d)) =
      (fun z : Bool => if z then (1:ℕ) else 0) ∘ (fun b => b (p+d)) := by
    funext b;cases hb : b (p+d) <;> simp [chosenSet,bit,hb]
  rw [he]
  exact continuous_of_discreteTopology.comp (continuous_apply _)

theorem infimum_perfect (h : k≤t) (hk : r≤k ∨ t≤k) (hpos : 0<k)
    (hv : Covers t r T) (he : delta t r=(r:ℝ)/mass t k) :
    ∃ S, PerfectSignal t k r S := by
  have hf (F : Finset Pt) : ∃ S : Set Pt, ∀ p∈F, receipt t k S p=r := by
    by_contra hn
    exact (gap_if_empty h hk hpos hv hn).ne he.symm
  have hc := isCompact_univ.inter_iInter_nonempty
    (fun p => {b : Pt → Bool | receipt t k (chosenSet b) p=r}) (receipt_closed t k r)
  suffices ∃ b : Pt → Bool, ∀ p, receipt t k (chosenSet b) p=r by
    exact this.elim fun b hb => ⟨_,hb⟩
  obtain ⟨b,_,hb⟩ := hc (by
    intro F
    obtain ⟨S,hS⟩ := hf F
    refine ⟨fun p => decide (p∈S),Set.mem_univ _,?_⟩
    have heq : chosenSet (fun p => decide (p∈S))=S := by ext;simp [chosenSet]
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,heq]
    exact hS)
  simp only [Set.mem_iInter,Set.mem_ofPred_eq] at hb
  exact ⟨b,hb⟩

end Broadcast.Grid
end
