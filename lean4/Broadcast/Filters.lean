import Broadcast.Adjacent

/-! A tabulated Boolean separating function on a projection. Hash
collisions have no logical cost; both sides of each use are checked. -/
namespace Broadcast.Packed
open Grid

structure FilterRule where
  side : Overlap
  modulus : ℕ
  bits : ℕ

def FilterRule.detect (u : FilterRule) (m : ℕ) :=
  u.bits.testBit (m % u.modulus)

def FilterRule.reject (m : ℕ) (u : FilterRule) :=
  m.testBit u.side.id && u.detect (u.side.near m)

def Filtered (M : ℕ) (K J : Dict) (L : List FilterRule) :=
  L.all (fun u => u.side.check M) &&
  K.every (fun m => L.all (fun u => !(u.detect (u.side.far m))) &&
    (L.any (FilterRule.reject m) || J.atKey m 0 == 1))

theorem filtered {M : ℕ} {K J : Dict} {L : List FilterRule} (hb : M ≼ₘ big)
    (hp : Filtered M K J L = true) {T : Set Pt} {p : Pt} (hc : Hit K (photo M T p))
    (ht : ∀ i, M.testBit i=true → p+coord i ∈ T → Hit K (photo M T (p+coord i))) :
    Hit J (photo M T p) := by
  rw [Filtered,Bool.and_eq_true] at hp
  have hj := (Bool.and_eq_true _ _).mp (hc.enforce hp.2) |>.2
  rw [Bool.or_eq_true,List.any_eq_true,beq_iff_eq] at hj
  rcases hj with ⟨u,hu,hm⟩|he
  · have hh := List.all_eq_true.mp hp.1 u hu
    rw [FilterRule.reject,Bool.and_eq_true] at hm
    have hi := (Overlap.property hh).1
    have hn := ht _ hi ((photo_bit hb hi).mp hm.1)
    have hv := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (hn.enforce hp.2)).1 u hu
    simp only [← Overlap.visible hh, hm.2] at hv
    cases hv
  · exact he

theorem filter_all {M : ℕ} {K J : Dict} {L : List FilterRule} (hb : M ≼ₘ big)
    (hp : Filtered M K J L = true) {T : Set Pt}
    (hc : ∀ p ∈ T, Hit K (photo M T p)) : ∀ p ∈ T, Hit J (photo M T p) :=
  fun p ht => filtered hb hp (hc p ht) (fun _ _ => hc _)

end Broadcast.Packed
