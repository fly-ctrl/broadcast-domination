import Broadcast.Stamped
import Broadcast.Discharge
import Broadcast.Transfer4
/-! A common 13-by-13 bit layout for stars at strengths three and
four. Addresses use the original Cartesian coordinates. -/
namespace Broadcast.Packed
open Grid Branch

def medium : ℕ := word marks
def snap (M : ℕ) (X : Config) := cluster X &&& M
noncomputable def photo (M : ℕ) (T : Set Pt) (p : Pt) := snap M (view (indicator T) p)

theorem medium_sub : medium ≼ₘ big := sub_iff.mpr (by decide +kernel)

theorem marks_coord : ∀ i : Fin 41, coord (mark i) = pos i := by decide +kernel

theorem marks_inside : medium = word ((List.range 41).map mark) := by decide +kernel

theorem snap_bit {M i : ℕ} (hM : M ≼ₘ big) (hi : M.testBit i = true) (X : Config) :
    (snap M X).testBit i = X (coord i) := by
  have hk : i ∈ allIDs := by rw [← test_word,big_ids]; exact hM _ hi
  rw [snap,Nat.testBit_and,hi,cluster_bit X hk,Bool.and_true]

theorem photo_bit {M i : ℕ} {T : Set Pt} {p : Pt}
    (hM : M ≼ₘ big) (hi : M.testBit i = true) :
    (photo M T p).testBit i = true ↔ p+coord i ∈ T := by
  rw [photo,snap_bit hM hi,view,ind_true]

theorem snap_big (X : Config) : snap big X = cluster X := sub_iff.mp (cluster_sub X)

theorem prefix_bit (X : Bits) (d k : ℕ) :
    (prefixMask X d).testBit k = true ↔ ∃ i, i<d ∧ mark i=k ∧ X i=true := by
  induction d with
  | zero => simp [prefixMask]
  | succ d ih =>
    have hh : (put d (prefixMask X d) (X d)).testBit k = true ↔
        (prefixMask X d).testBit k=true ∨ (mark d=k ∧ X d=true) := by
      cases ht : X d <;> simp [put,Nat.shiftLeft_eq,Nat.testBit_two_pow]
    rw [prefixMask,hh,ih]
    constructor
    · rintro (⟨i,hi,hv⟩|hv)
      · exact ⟨i,by omega,hv⟩
      · exact ⟨d,by omega,hv⟩
    rintro ⟨i,hi,hv⟩
    by_cases he : i=d
    · subst i; exact Or.inr hv
    · exact Or.inl ⟨i,by omega,hv⟩

theorem prefix_eq {X : Config} (hx : X 0=true) : prefixMask (fixed (bits X)) 41 = snap medium X := by
  have he : fixed (bits X) = bits X := by
    ext i
    by_cases hi : i=0
    · simp [fixed,hi,hx]
    · simp [fixed,hi]
  rw [he]
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  have hk : medium.testBit k = true ↔ ∃ i, i<41 ∧ mark i=k := by
    rw [marks_inside,test_word,List.mem_map]; simp only [List.mem_range]
  rw [prefix_bit]
  constructor
  · rintro ⟨i,hi,rfl,hb⟩
    rw [snap_bit medium_sub (hk.mpr ⟨i,hi,rfl⟩),marks_coord ⟨i,hi⟩]
    exact hb
  intro hv
  have hm := below_right (cluster X) medium _ hv
  rw [snap_bit medium_sub hm] at hv
  obtain ⟨i,hi,rfl⟩ := hk.mp hm
  rw [marks_coord ⟨i,hi⟩] at hv
  exact ⟨i,hi,rfl,hv⟩

def Hit (K : Dict) (m : ℕ) := K.atKey m 0 = 1
instance (K : Dict) (m : ℕ) : Decidable (Hit K m) := by unfold Hit; infer_instance

def Dict.every (f : ℕ → Bool) : Dict → Bool
  | .empty => true
  | .step k _ l r => f k && l.every f && r.every f

theorem Hit.enforce {K : Dict} {m : ℕ} {f : ℕ → Bool} (h : Hit K m)
    (ha : K.every f=true) : f m=true := by
  induction K with
  | empty => cases h
  | step k v l r il ir =>
    simp only [Dict.every,Bool.and_eq_true] at ha
    rw [Hit,Dict.atKey] at h
    by_cases he : m=k
    · rw [he,ha.1.1]
    simp only [beq_eq_false_iff_ne.mpr he,cond_false] at h
    split at h
    · exact il h ha.1.2
    · exact ir h ha.2

end Broadcast.Packed
