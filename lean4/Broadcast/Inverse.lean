import Broadcast.CloseG
/-! A computable upper bound for any single receiver, with a
kernel proof of the index ranges used by the finite checker. -/
open Finset
namespace Broadcast.Grid.Index
variable {t r : ℕ} {p q z w x y i j : ℤ}

def interval (l u : ℤ) := (List.range (u+1-l).toNat).map fun i : ℕ => (i:ℤ)+l

theorem segment_mem {a l u : ℤ} (hh : l ≤ a) (hu : a ≤ u) : a ∈ interval l u := by
  rw [interval,List.mem_map]
  refine ⟨(a-l).toNat,List.mem_range.mpr ?_,?_⟩ <;> omega

theorem distinct (l u : ℤ) : (interval l u).Nodup := by
  apply List.Nodup.map _ List.nodup_range
  intro a b hh
  exact_mod_cast add_right_cancel hh

def inner (l u d : ℤ) := interval (- ((-l)/d)) (u/d)

theorem inner_mem {a l u d : ℤ} (hd : 0 < d) (hl : l ≤ a*d) (hu : a*d ≤ u) :
    a ∈ inner l u d := by
  apply segment_mem _ ((Int.le_ediv_iff_mul_le hd).mpr hu)
  have hh : -a ≤ (-l)/d := (Int.le_ediv_iff_mul_le hd).mpr (by rw [neg_mul,neg_le_neg_iff]; exact hl)
  omega

def bounds (b d a : ℤ) := inner (b-d) (b+d) a

def probes (t p q z w x y : ℤ) : List Pt :=
  bounds (w*x+z*y) ((t-1)*(w+z)) (H p q z w) ×ˢ
    bounds (p*y-q*x) ((t-1)*(p+q)) (H p q z w)

theorem Hit.inside (h : Normal p q z w) (hh : Hit t p q z w x y i j) :
    (i,j) ∈ probes t p q z w x y := by
  obtain ⟨hx,hu,hy,hv⟩ := hh
  have hw := h.hp.le.trans h.hw
  have h₁ : x-t+1 ≤ i*p-j*z := by omega
  have h₂ : i*p-j*z ≤ x+t-1 := by omega
  have h₃ : y-t+1 ≤ i*q+j*w := by omega
  have h₄ : i*q+j*w ≤ y+t-1 := by omega
  apply List.mem_product.mpr
  constructor <;> apply inner_mem h.pos <;> unfold H
  · linarith only [mul_le_mul_of_nonneg_left h₁ hw,mul_le_mul_of_nonneg_left h₃ h.hz]
  · linarith only [mul_le_mul_of_nonneg_left h₂ hw,mul_le_mul_of_nonneg_left h₄ h.hz]
  · linarith only [mul_le_mul_of_nonneg_left h₃ h.hp.le,mul_le_mul_of_nonneg_left h₂ h.hq]
  · linarith only [mul_le_mul_of_nonneg_left h₄ h.hp.le,mul_le_mul_of_nonneg_left h₁ h.hq]

def bad (t r : ℕ) (p q z w x y : ℤ) : Bool :=
  decide (x%2=y%2) && decide (((probes t p q z w x y).map (light t p q z w x y)).sum < r)

theorem Case.not_bad (h : Case t r p q z w) (x y : ℤ) : bad t r p q z w x y = false := by
  have hu : (probes t p q z w x y).Nodup := List.Nodup.product (distinct ..) (distinct ..)
  by_cases he : x%2=y%2
  · have hh := h.test (probes t p q z w x y).toFinset he
      (fun _ _ hk => List.mem_toFinset.mpr (hk.inside h.toNormal))
    rw [List.sum_toFinset _ hu] at hh
    simp [bad,hh.not_gt]
  · simp [bad,he]

def catches (t r : ℕ) (p q z w : ℤ) : Bool :=
  let f := bad t r p q z w
  let x := (p-z)/2
  let y := (q+w)/2
  let a := -(z/2)
  let b := w/2
  let d := 2*((t:ℤ)/4)
  f x (y+(x-y)%2) || f ((w-t)%2) (w-t) || f (a+(b-a)%2) b ||
    f 0 d || f d 0 || f 0 t || (List.range (t+1)).any fun u => f (-t) (u:ℕ)

theorem Case.escape (h : Case t r p q z w) : catches t r p q z w = false := by
  simp [catches,h.not_bad]

end Broadcast.Grid.Index
