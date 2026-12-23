import Broadcast.Rounding
/-! Exact integer scores of Theorem I. The functions with a final
argument are also available with arbitrary rounding ties. -/
namespace Broadcast.Grid.Index
variable {t r : ℕ} {p q z w x j i : ℤ}

def six (t r : ℕ) := r=12 ∧ t%6=0
instance (t r) : Decidable (six t r) := by unfold six; infer_instance

def X (t r : ℕ) := choose (D t r-half r) 2 (half r)
def Jₛ (t r : ℕ) := choose (3*M t r) 16 (M t r)
def Iₛ (t r : ℕ) := (3*M t r+5+8)/16

def firstScore (t r : ℕ) (x : ℤ) :=
  if six t r then (D t r)^2+24 else ideal t r-(D t r-half r-2*x)^2
def secondScore (t r : ℕ) (j : ℤ) :=
  if e t r = 1 then H₂ t r else 6*M t r*j-16*j^2
def thirdScore (t r : ℕ) (i : ℤ) :=
  if e t r = 1 then 0 else
    (M t r+1-2*i)*(4*i-2)+(M t r+1-4*i)*(2*i)
def S₁ (t r : ℕ) := firstScore t r (X t r)
def S₂ (t r : ℕ) := if e t r = 1 then H₂ t r else secondScore t r (Jₛ t r)
def S₃ (t r : ℕ) := thirdScore t r (Iₛ t r)
def target (t r : ℕ) := if t=8 ∧ r=8 then 78 else max (S₁ t r) (max (S₂ t r) (S₃ t r))

theorem near_x (t r) : Nearest (D t r-half r) 2 (half r) (X t r) := chosen _ _ (by decide)
theorem near_j (t r) : Nearest (3*M t r) 16 (M t r) (Jₛ t r) := chosen _ _ (by decide)
theorem near_i (t r) : Nearest (3*M t r+5) 16 1 (Iₛ t r) := round16 _

theorem S₂_eq (t r) : S₂ t r = secondScore t r (Jₛ t r) := by
  unfold S₂ secondScore; split_ifs <;> rfl

theorem third_loss (he : e t r=0) (i : ℤ) :
    16*thirdScore t r i = 9*(M t r)^2-(3*M t r+5-16*i)^2-2*M t r-7 := by
  rw [thirdScore,if_neg (by omega)]
  ring

theorem first_best (hc : Int.gcd x (half r) = 1) :
    firstScore t r x ≤ S₁ t r := by
  unfold S₁ firstScore
  split
  · exact le_rfl
  · exact sub_le_sub_left ((near_x t r).sq hc) _

theorem second_best (hc : Int.gcd j (M t r) = 1) :
    secondScore t r j ≤ S₂ t r := by
  rw [S₂_eq]
  unfold secondScore
  split
  · exact le_rfl
  · linarith only [(near_j t r).sq hc]

theorem third_best (i : ℤ) : thirdScore t r i ≤ S₃ t r := by
  rcases even_or_odd t r with h|h
  · unfold S₃
    linarith only [third_loss h i,third_loss h (Iₛ t r),(near_i t r).sq (Int.gcd_one_right i)]
  · simp [S₃,thirdScore,h]

theorem tie₁ (h : Nearest (D t r-half r) 2 (half r) x) : firstScore t r x = S₁ t r := by
  unfold S₁ firstScore
  rw [h.tie (near_x t r)]

theorem tie₂ (h : Nearest (3*M t r) 16 (M t r) j) : secondScore t r j = S₂ t r := by
  rw [S₂_eq]
  unfold secondScore
  split
  · rfl
  · linarith only [h.tie (near_j t r)]

theorem tie₃ (h : Nearest (3*M t r+5) 16 1 i) : thirdScore t r i = S₃ t r := by
  rcases even_or_odd t r with he|he
  · unfold S₃
    linarith only [third_loss he i,third_loss he (Iₛ t r),h.tie (near_i t r)]
  · simp [S₃,thirdScore,he]

theorem even_loss (he : e t r=0) :
    9*(M t r)^2-2*M t r-71 ≤ 16*S₃ t r := by
  have hh : (3*M t r+5-16*Iₛ t r)^2 ≤ 64 := by
    rw [← show (8:ℤ)^2=64 by decide,sq_le_sq,abs_of_pos (by decide : 0<(8:ℤ)),abs_le]
    unfold Iₛ; omega
  unfold S₃
  linarith only [hh,third_loss he (Iₛ t r)]

theorem targets (t r) : S₁ t r ≤ target t r ∧ S₂ t r ≤ target t r ∧ S₃ t r ≤ target t r := by
  unfold target
  split
  next h => obtain ⟨rfl,rfl⟩ := h; decide +kernel
  · constructor
    · exact le_max_left ..
    · exact ⟨(le_max_left ..).trans (le_max_right ..),(le_max_right ..).trans (le_max_right ..)⟩

theorem Second.eligible_iff (h : Second t r p q z w j) :
    Eligible p q z w ↔ e t r=1 ∨ Int.gcd j (M t r) = 1 := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  unfold Eligible P₂ Q₂ Z₂ W₂
  rw [show (M t r+e t r-2*j-(M t r+e t r-4*j))/2=j by omega,
      show (4*j-e t r+(2*j-e t r))/2= -e t r+3*j by omega,
      show (M t r+e t r-2*j+(M t r+e t r-4*j))/2=M t r+e t r+(-3)*j by omega,
      show (4*j-e t r-(2*j-e t r))/2=j by omega,gcd_shift,gcd_slip,Int.gcd_neg]
  rcases even_or_odd t r with he|he
  · rw [he,add_zero,Int.gcd_comm (M t r)]
    simp only [Int.gcd_zero_right,zero_ne_one,false_or]
    refine ⟨fun hh => ?_,Or.inr⟩
    rcases hh with h|h
    · rw [Int.gcd_eq_natAbs,h,Nat.gcd_one_left]
    · exact h
  · simp [he]

theorem Second.standard_bound (h : Second t r p q z w j) (he : Eligible p q z w) :
    H p q z w ≤ S₂ t r := by
  rcases even_or_odd t r with ho|ho
  · have hh := (h.eligible_iff.mp he).resolve_left (by omega)
    apply le_trans _ (second_best hh)
    rw [h.score,secondScore,if_neg (by omega),Index.score,N,ho]
    exact le_of_eq (by ring)
  · rw [S₂,if_pos ho]; exact h.opt

end Broadcast.Grid.Index
