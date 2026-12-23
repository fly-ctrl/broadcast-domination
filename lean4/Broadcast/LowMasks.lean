import Broadcast.Convolution
import Broadcast.PriceData

/-! At a receiver only the masks of signal at most 5 need branching.
We prove that the test examines every such submask. -/
set_option exponentiation.threshold 1024
namespace Broadcast.Packed

def order : List ℕ := [252,330,258,246,174,408,336,324,264,240,180,168,96,
  486,414,402,342,318,270,234,186,162,102,90,18]

theorem order_full : word order = small := by decide +kernel

theorem unit_positions {i : ℕ} (hi : i ∈ localIDs) (h : weight i = 1) : i ∈ units := by
  have h₁ : localIDs.all (fun j => weight j != 1 || units.contains j) = true := by decide +kernel
  have he := List.all_eq_true.mp h₁ i hi
  simpa [h] using he

theorem missing {m n : ℕ} (h : m ≼ₘ n) (he : m ≠ n) (hn : n ≼ₘ small) :
    ∃ i ∈ localIDs, m.testBit i = false ∧ n.testBit i = true := by
  by_contra! h'
  refine he (h.eq ?_)
  intro i hi
  have hm := hn i hi
  rw [← small_ids,test_word] at hm
  exact Bool.eq_true_of_not_eq_false (fun hh => h' i hm hh hi)

theorem sig_strict {m n : ℕ} (h : m ≼ₘ n) (he : m ≠ n) (hn : n ≼ₘ small) :
    sig m < sig n := by
  obtain ⟨i,hi,hm,hy⟩ := missing h he hn
  have hl := sig_le (h.add_one hy) hn
  rw [sig_cons hi (h.trans hn) hm] at hl
  have := of_decide_eq_true (List.all_eq_true.mp no_carry.2.2.2 i hi)
  omega

theorem increment {m n : ℕ} (h : m ≼ₘ n) (he : m ≠ n) (hn : n ≼ₘ small)
    (hl : sig n ≤ sig m + 1) :
    ∃ i ∈ units, m.testBit i = false ∧ m ||| 2^i = n := by
  obtain ⟨i,hi,hm,hy⟩ := missing h he hn
  have ha := sig_le (h.add_one hy) hn
  have hk := sig_cons hi (h.trans hn) hm
  have := of_decide_eq_true (List.all_eq_true.mp no_carry.2.2.2 i hi)
  refine ⟨i,unit_positions hi (by omega),hm,?_⟩
  by_contra h'
  have := sig_strict (h.add_one hy) h' hn
  omega

namespace Scale

def walk (a : Scale) (L : List Row) : List ℕ → ℕ → Bool
  | [],m => sig m > 5 || a.review L m (sig m)
  | i::is,m => sig m > 5 || (a.walk L is m && a.walk L is (m ||| 2^i))

theorem walk_sound {a : Scale} {L : List Row} {I : List ℕ} {m n : ℕ}
    (h : a.walk L I m = true) (hm : m ≼ₘ n) (hn : n ≼ₘ small)
    (hu : n ≼ₘ m ||| word I) (hs : sig n ≤ 5) : a.review L n (sig n) = true := by
  induction I generalizing m with
  | nil =>
    simp only [word,Nat.or_zero] at hu
    have hh := hm.eq hu
    subst m
    simpa [walk,not_lt.mpr hs] using h
  | cons i I ih =>
    have hv : ¬ sig m > 5 := not_lt_of_ge ((sig_le hm hn).trans hs)
    simp only [walk,hv,decide_false,Bool.false_or,Bool.and_eq_true] at h
    by_cases hi : n.testBit i = true
    · apply ih h.2 (hm.add_one hi)
      rwa [Nat.or_assoc]
    · apply ih h.1 hm
      intro j hj
      have hv := hu j hj
      have hij : i ≠ j := by rintro rfl; contradiction
      simpa [word,Nat.testBit_two_pow,hij] using hv

def Review (a : Scale) (L : List Row) :=
  ∀ m, m ≼ₘ small → sig m ≤ 5 → a.review L m (sig m) = true

theorem proved {a : Scale} {L : List Row} (h : a.walk L order 0 = true) : a.Review L :=
  fun _ hm hs => walk_sound h (zero_sub _) hm (by rwa [Nat.zero_or,order_full]) hs

end Scale
end Broadcast.Packed
