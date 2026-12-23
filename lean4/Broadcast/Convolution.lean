import Broadcast.Fields
import Broadcast.Base

/-! One product evaluates a local signal. The carry bounds below
are checked before using the formula, for every submask. -/
set_option exponentiation.threshold 1024
namespace Broadcast.Packed

theorem small_ids : word localIDs = small := by decide +kernel
theorem big_ids : word allIDs = big := by decide +kernel

def sig (m : ℕ) := m*coef / pivot % 64
def weight (i : ℕ) := sig (2^i)
def lo (i : ℕ) := (2^i*coef) % pivot
def hi (i : ℕ) := (2^i*coef / pivot) / 64

def tally (L : List ℕ) (f : ℕ → ℕ) (m : ℕ) :=
  (L.map fun i => if m.testBit i then f i else 0).sum

theorem no_carry :
    proper localIDs = true ∧ (localIDs.map lo).sum < pivot ∧
    (localIDs.map weight).sum = 44 ∧ localIDs.all (fun i => 0 < weight i) = true := by
  decide +kernel

theorem digit (m : ℕ) : sig m = m*coef / pivot % 64 := by
  rfl

theorem split_atom (i : ℕ) :
    2^i*coef = lo i + pivot * (weight i + 64*hi i) := by
  rw [lo,weight,digit,hi,Nat.mod_add_div,Nat.mod_add_div]

theorem split_sum (L : List ℕ) (m : ℕ) :
    (L.map (fun i => if m.testBit i then 2^i else 0)).sum * coef =
      tally L lo m + pivot * (tally L weight m + 64*tally L hi m) := by
  induction L with
  | nil => simp [tally]
  | cons i L ih =>
    simp only [tally,List.map_cons,List.sum_cons] at *
    cases he : m.testBit i
    · simpa using ih
    · simp only [if_true,Nat.add_mul,split_atom i,ih]
      ring

theorem tally_le (L : List ℕ) (f : ℕ → ℕ) (m : ℕ) : tally L f m ≤ (L.map f).sum :=
  List.sum_le_sum (fun i _ => by split <;> omega)

theorem dot {m : ℕ} (hm : m ≼ₘ small) : sig m = tally localIDs weight m := by
  obtain ⟨hp,hl,hw,_⟩ := no_carry
  have he := split_sum localIDs m
  rw [← expand hp,small_ids,sub_iff.mp hm] at he
  have hl' := (tally_le localIDs lo m).trans_lt hl
  have hw' : tally localIDs weight m < 64 := (tally_le _ _ _).trans_lt (by omega)
  rw [digit,he,Nat.add_mul_div_left _ _ (by decide : 0 < pivot),
    Nat.div_eq_of_lt hl',zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hw']

theorem sig_le {m n : ℕ} (h : m ≼ₘ n) (hn : n ≼ₘ small) : sig m ≤ sig n := by
  rw [dot (h.trans hn),dot hn]
  apply List.sum_le_sum
  intro i _
  split_ifs <;> first | omega | exact False.elim (by grind [Below])

theorem sig_bound {m : ℕ} (hm : m ≼ₘ small) : sig m ≤ 44 :=
  (dot hm).le.trans ((tally_le _ _ _).trans_eq no_carry.2.2.1)

theorem sig_cons {m i : ℕ} (hi : i ∈ localIDs) (hm : m ≼ₘ small)
    (he : m.testBit i = false) : sig (m ||| 2^i) = sig m+weight i := by
  have ha : 2^i ≼ₘ small := single_sub.mpr (by rw [← small_ids,test_word]; exact hi)
  rw [dot (below_join hm ha),dot hm,show weight i = sig (2^i) from rfl,dot ha]
  unfold tally
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [Nat.testBit_or,Nat.testBit_two_pow]
  by_cases hx : i = j
  · subst j; simp [he]
  · simp [hx]

end Broadcast.Packed
