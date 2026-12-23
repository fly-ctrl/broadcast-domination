import Broadcast.Directions
/-! Level coordinates and exact spacings along occupied lines. -/
namespace Broadcast.Grid

variable {b : Bool} {d x y : ℤ} {p : Pt} {T : Set Pt}

theorem add_strand (b : Bool) (p : Pt) (x l : ℤ) :
    p + strand b x l = strand b (p.1+x) (level b p+l) := by
  rw [strand_add,strand_level]

def Occupied (b : Bool) (T : Set Pt) (l : ℤ) := ∃ x, strand b x l ∈ T

theorem occupied (b : Bool) (hp : p ∈ T) : Occupied b T (level b p) :=
  ⟨_,by rw [strand_level];exact hp⟩

structure Spacing (b : Bool) (T : Set Pt) (d : ℤ) : Prop where
  positive : 0 < d
  stride : ∀ p ∈ T, p+strand b d 0 ∈ T ∧ p+strand b (-d) 0 ∈ T
  gap : ∀ p ∈ T, ∀ i : ℤ, 0 < i → i < d → p+strand b i 0 ∉ T

theorem Spacing.row (h : Spacing b T d) {l a : ℤ} (ha : strand b a l ∈ T) (x : ℤ) :
    strand b x l ∈ T ↔ x%d=a%d := by
  have hh (j : ℤ) : strand b (a+j*d) l ∈ T := by
    have hx := line (P:=fun p => p ∈ T) h.stride ha j
    simpa [← strand_add] using hx
  let e := (x-a)%d
  let j := (x-a)/d
  have he : 0 ≤ e := Int.emod_nonneg _ h.positive.ne'
  have he' : e < d := Int.emod_lt_of_pos _ h.positive
  have hx : a+j*d+e=x := by
    have := Int.emod_add_mul_ediv (x-a) d
    unfold j e;rw [mul_comm];omega
  have hz : x%d=a%d ↔ e=0 := by
    rw [eq_comm (a:=x%d)]
    change a ≡ x [ZMOD d] ↔ (x-a)%d=0
    rw [Int.modEq_iff_dvd,Int.dvd_iff_emod_eq_zero]
  rw [hz]
  constructor
  · intro ht
    by_contra hn
    have hu := h.gap _ (hh j) e (by omega) he'
    rw [← strand_add,add_zero,hx] at hu
    exact hu ht
  · intro hh'
    rw [← hx,hh',add_zero]
    exact hh j

theorem Spacing.choose_row (h : Spacing b T d) {l : ℤ} (ha : Occupied b T l) :
    ∃ a, 0 ≤ a ∧ a < d ∧ ∀ x : ℤ, strand b x l ∈ T ↔ x%d=a := by
  obtain ⟨x,hx⟩ := ha
  exact ⟨x%d,Int.emod_nonneg _ h.positive.ne',Int.emod_lt_of_pos _ h.positive,h.row hx⟩

end Broadcast.Grid

namespace Broadcast.Packed
open Grid

def readsAs (M m : ℕ) (d : Pt) (bit : Bool) :=
  M.testBit (index d) && coord (index d) == d && m.testBit (index d) == bit

theorem read_entry {M : ℕ} {T : Set Pt} {p d : Pt} {bit : Bool} (hm : M ≼ₘ big)
    (h : readsAs M (photo M T p) d bit=true) : p+d ∈ T ↔ bit=true := by
  simp only [readsAs,Bool.and_eq_true,beq_iff_eq] at h
  have hh := photo_bit (T:=T) (p:=p) hm h.1.1
  rwa [h.2,h.1.2,iff_comm] at hh

def levelHit (M m : ℕ) (b : Bool) (l : ℤ) (xs : List ℤ) :=
  xs.any fun x => readsAs M m (strand b x l) true

theorem on_level {M : ℕ} {T : Set Pt} {p : Pt} {b : Bool} {l : ℤ} {xs : List ℤ}
    (hm : M ≼ₘ big) (h : levelHit M (photo M T p) b l xs=true) :
    Occupied b T (level b p+l) := by
  obtain ⟨x,_,hx⟩ := List.any_eq_true.mp h
  exact ⟨_,add_strand b p x l ▸ (read_entry hm hx).mpr rfl⟩

end Broadcast.Packed
