import Broadcast.Grid
import Mathlib.Tactic.LinearCombination

/-! §§5,7. Scaled counts on the parity sublattice in (u,v) coordinates. -/
open Finset
noncomputable section
namespace Broadcast.Long
abbrev P := ℤ × ℤ

def valid (p : P) := p.1%2 = p.2%2
instance (p : P) : Decidable (valid p) := inferInstanceAs (Decidable (p.1%2 = p.2%2))

def color (a b e : ℤ) := (Ico a b).filter (fun x => x%2 = e)

theorem color_card {a b e : ℤ} (h : a ≤ b) (he : 0 ≤ e ∧ e ≤ 1) :
    ((color a b e).card : ℤ) = (b+1-e)/2 - (a+1-e)/2 := by
  have hcard : (color a b e).card = (Ico ((a+1-e)/2) ((b+1-e)/2)).card := by
    apply card_bij' (fun x _ => x/2) (fun i _ => 2*i+e)
    · intro x hx
      simp only [color,mem_filter,mem_Ico] at hx ⊢
      omega
    · intro i hi
      simp only [color,mem_filter,mem_Ico] at hi ⊢
      omega
    · intros; omega
    · intro x hx
      simp only [color,mem_filter,mem_Ico] at hx ⊢
      omega
  rw [hcard,Int.card_Ico]
  omega

def imbalance (a b : ℤ) : ℤ := b%2-a%2

theorem colors {a b : ℤ} (h : a ≤ b) :
    ((color a b 0).card:ℤ) + (color a b 1).card = b-a ∧
    ((color a b 0).card:ℤ) - (color a b 1).card = imbalance a b := by
  rw [color_card h (by decide : (0:ℤ) ≤ 0 ∧ (0:ℤ) ≤ 1),
    color_card h (by decide : (0:ℤ) ≤ 1 ∧ (1:ℤ) ≤ 1)]
  unfold imbalance
  omega

def rect (a b c d : ℤ) : Finset P := (Ico a b ×ˢ Ico c d).filter valid

@[simp] theorem mem_rect {p : P} {a b c d : ℤ} :
    p ∈ rect a b c d ↔ (a ≤ p.1 ∧ p.1 < b) ∧ (c ≤ p.2 ∧ p.2 < d) ∧ valid p := by
  simp [rect,and_assoc]

def area (s : Finset P) : ℤ := 2*s.card

theorem area_mono {s t : Finset P} (h : s ⊆ t) : area s ≤ area t := by
  have := card_le_card h
  unfold area
  omega

theorem rect_area {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d) :
    area (rect a b c d) = (b-a)*(d-c) + imbalance a b * imbalance c d := by
  have he : rect a b c d =
      (color a b 0 ×ˢ color c d 0) ∪ (color a b 1 ×ˢ color c d 1) := by
    ext p
    simp only [mem_rect,valid,mem_union,mem_product,color,mem_filter,mem_Ico]
    omega
  have hd : Disjoint (color a b 0 ×ˢ color c d 0) (color a b 1 ×ˢ color c d 1) := by
    rw [disjoint_left]
    intro p h1 h2
    simp only [color,mem_product,mem_filter] at h1 h2
    omega
  rw [he,area,card_union_of_disjoint hd,card_product,card_product]
  push_cast
  rw [← (colors hab).1,← (colors hcd).1,← (colors hab).2,← (colors hcd).2]
  ring

theorem rect_estimate {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d) :
    (b-a)*(d-c)-1 ≤ area (rect a b c d) ∧ area (rect a b c d) ≤ (b-a)*(d-c)+1 := by
  rw [rect_area hab hcd]
  have hl : -1 ≤ imbalance a b := by unfold imbalance; omega
  have hu : imbalance a b ≤ 1 := by unfold imbalance; omega
  interval_cases imbalance a b <;> unfold imbalance <;> omega

def core (D : ℤ) (q : P) : Finset P :=
  rect (q.1-D/2) (q.1+(D+1)/2) (q.2-D/2) (q.2+(D+1)/2)

theorem core_area {D : ℤ} (hD : 0 ≤ D) {q : P} (hq : valid q) :
    area (core D q) = D^2+D%2 := by
  rw [core,rect_area (by omega) (by omega)]
  unfold valid at hq
  have eq (x : ℤ) : x+(D+1)/2-(x-D/2) = D := by omega
  rw [eq,eq,← pow_two]
  congr 1
  unfold imbalance
  have ht : D%2 = 0 ∨ D%2 = 1 := by omega
  have ha : (q.1-D/2)%2 = 0 ∨ (q.1-D/2)%2 = 1 := by omega
  rcases ht with he|he <;> rcases ha with hp|hp
  all_goals
    have h1 : (q.2-D/2)%2 = (q.1-D/2)%2 := by omega
    rw [h1,hp,he]
    first
    | rw [show (q.1+(D+1)/2)%2 = 0 by omega,show (q.2+(D+1)/2)%2 = 0 by omega]; norm_num
    | rw [show (q.1+(D+1)/2)%2 = 1 by omega,show (q.2+(D+1)/2)%2 = 1 by omega]; norm_num

@[simp] theorem mem_core {D : ℤ} {q p : P} : p ∈ core D q ↔
    (q.1-D/2 ≤ p.1 ∧ p.1 < q.1+(D+1)/2) ∧
    (q.2-D/2 ≤ p.2 ∧ p.2 < q.2+(D+1)/2) ∧ valid p := mem_rect

theorem core_inter {D : ℤ} (p q : P) (hx : |p.1-q.1| ≤ D) (hy : |p.2-q.2| ≤ D) :
    (D-|p.1-q.1|)*(D-|p.2-q.2|)-1 ≤ area (core D p ∩ core D q) := by
  have eq (x y : ℤ) :
      min x y+(D+1)/2-(max x y-D/2) = D-|x-y| := by
    rw [abs_eq_max_neg]
    omega
  have he : core D p ∩ core D q = rect
      (max p.1 q.1-D/2) (min p.1 q.1+(D+1)/2)
      (max p.2 q.2-D/2) (min p.2 q.2+(D+1)/2) := by
    ext a
    rw [mem_inter,mem_core,mem_core,mem_rect]
    by_cases ha : valid a <;> simp [ha]
    omega
  rw [he, ← eq, ← eq]
  exact (rect_estimate (by have := eq p.1 q.1; omega)
    (by have := eq p.2 q.2; omega)).1

end Broadcast.Long
end
