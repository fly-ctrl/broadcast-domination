import Broadcast.Normalize
import Broadcast.Boxes
/-! The two single-lattice constructions of Theorem G. -/
namespace Broadcast.Grid.Index
variable {t r : ℕ} {j a b : ℤ}

theorem gap_family (h : Range t r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ r)
    (h₁ : a%2=r%2) (h₂ : b%2=r%2) :
    Parity (D t r) b a (D t r) ∧ Covers t r (form (D t r) b a (D t r)) ∧
      H (D t r) b a (D t r) = (D t r)^2 + a*b := by
  have hp : Parity (D t r) b a (D t r) := by constructor <;> unfold D <;> omega
  refine ⟨hp,hp.of_served ?_,by unfold H; ring⟩
  have hg : Plane.Gap.Good t r (D t r) a b := by
    constructor
    · unfold D; push_cast; rfl
    · exact_mod_cast (show 0 < r by have := h.hr; omega)
    · exact_mod_cast h.ht
    · exact_mod_cast ha
    · exact_mod_cast hb
    · exact_mod_cast hab
  exact Plane.Gap.served hg

theorem attain₁ (h : Range t r) :
    ∃ T, Single T ∧ Covers t r T ∧ density T = 2/(H₁ t r:ℝ) := by
  obtain ⟨a,b,hs,ha,hb,hf⟩ := F_widths h.hr
  obtain ⟨hp,hc,hd⟩ := gap_family h (a:=a) (b:=b) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have he : H (D t r) b a (D t r) = H₁ t r := by rw [hd,H₁,← hf]; simp
  have hu : 0 < H (D t r) b a (D t r) := by rw [hd]; have := h.dpos; positivity
  exact ⟨_,hp.single hu.ne',hc,by rw [hp.density_eq hu,he]⟩

def P₂ (t r : ℕ) (j : ℤ) := M t r+e t r-2*j
def Q₂ (t r : ℕ) (j : ℤ) := M t r+e t r-4*j
def Z₂ (t r : ℕ) (j : ℤ) := 2*j-e t r
def W₂ (t r : ℕ) (j : ℤ) := 4*j-e t r
def second (t r : ℕ) (j : ℤ) := form (P₂ t r j) (Q₂ t r j) (Z₂ t r j) (W₂ t r j)
def score (t r : ℕ) (j : ℤ) := 6*N t r*j-16*j^2-2*e t r*(M t r+1)
def Near (t r : ℕ) (j : ℤ) : Prop := -8 ≤ 3*N t r-16*j ∧ 3*N t r-16*j ≤ 8
def Fits (t r : ℕ) (j : ℤ) : Prop :=
  9*C t r ≤ 32*P₂ t r j ∧ 32*P₂ t r j ≤ 11*C t r ∧ 32*e t r ≤ C t r ∧ 13*C t r ≤ 40*t

instance (t r : ℕ) (j : ℤ) : Decidable (Near t r j) := by unfold Near; infer_instance
instance (t r : ℕ) (j : ℤ) : Decidable (Fits t r j) := by unfold Fits; infer_instance

theorem second_parity (t r j) : Parity (P₂ t r j) (Q₂ t r j) (Z₂ t r j) (W₂ t r j) := by
  constructor <;> simp only [P₂,Q₂,Z₂,W₂] <;> omega

theorem second_H (t r j) : H (P₂ t r j) (Q₂ t r j) (Z₂ t r j) (W₂ t r j) = score t r j := by
  unfold H P₂ Q₂ Z₂ W₂ score N
  rcases even_or_odd t r with h|h <;> rw [h] <;> ring

theorem score_loss (t r j) :
    16*score t r j = 9*(N t r)^2-32*e t r*(M t r+1)-(3*N t r-16*j)^2 := by
  unfold score; ring

theorem near_d (t r : ℕ) : Near t r (d t r) := by have := rounding t r; unfold Near; omega

theorem best_score (t r j) : score t r j ≤ H₂ t r ∧ (score t r j = H₂ t r ↔ Near t r j) := by
  change score t r j ≤ score t r (d t r) ∧ (score t r j = score t r (d t r) ↔ Near t r j)
  have he : Near t r j → (3*N t r-16*j)^2 = (3*N t r-16*d t r)^2 := by
    intro hj
    unfold Near at hj
    have := rounding t r
    by_cases h : j=d t r
    · rw [h]
    · have hl : 3*N t r-16*j = -(3*N t r-16*d t r) := by omega
      rw [hl,neg_sq]
  by_cases hn : Near t r j
  · have hh : score t r j = score t r (d t r) := by
      linarith only [score_loss t r j,score_loss t r (d t r),he hn]
    exact ⟨hh.le,iff_of_true hh hn⟩
  · have ha := near_d t r
    have h₁ : (3*N t r-16*d t r)^2 ≤ 64 := by
      unfold Near at ha
      nlinarith only [mul_nonneg (show 0 ≤ 8+(3*N t r-16*d t r) by omega)
        (show 0 ≤ 8-(3*N t r-16*d t r) by omega)]
    have h₂ : 64 < (3*N t r-16*j)^2 := by
      unfold Near at hn
      push Not at hn
      have hh : 3*N t r-16*j < -8 ∨ 8 < 3*N t r-16*j := by omega
      rcases hh with hu|hu <;> nlinarith only [hu]
    have hh : score t r j < score t r (d t r) := by
      linarith only [score_loss t r j,score_loss t r (d t r),h₁,h₂]
    exact ⟨hh.le,iff_of_false hh.ne hn⟩

theorem near_fits (h : Range t r) (hg : H₁ t r ≤ H₂ t r) (hc : 48 ≤ C t r) (hj : Near t r j) :
    Fits t r j := by
  have hh := h.large_ratio hc (by linarith only [hg,h.upper₂])
  have := even_or_odd t r
  have := recombine t r
  unfold Near N at hj
  unfold Fits P₂; omega

theorem fits_cover (h : Range t r) (hj : Fits t r j) : Covers t r (second t r j) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hj
  apply (second_parity t r j).of_served
  have ha : (0:ℝ) < C t r := by exact_mod_cast (show 0 < C t r by have := h.cpos; omega)
  have hb : 9*(C t r:ℝ) ≤ 32*(P₂ t r j:ℝ) := by exact_mod_cast h₁
  have hc : 32*(P₂ t r j:ℝ) ≤ 11*C t r := by exact_mod_cast h₂
  have hd : 32*(e t r:ℝ) ≤ C t r := by exact_mod_cast h₃
  have he : 13*(C t r:ℝ) ≤ 40*t := by exact_mod_cast h₄
  have hf : 3*(t:ℝ) ≤ C t r := by exact_mod_cast h.cmin
  have hh : (0:ℝ) ≤ e t r := by exact_mod_cast (show 0 ≤ e t r by have := even_or_odd t r; omega)
  have hi : (C t r:ℝ) = 2*M t r+(e t r:ℝ) := by exact_mod_cast recombine t r
  have hk := Plane.box_G ha (p:=P₂ t r j) (h:=(e t r:ℝ)/2) (t:=t)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hu : (r:ℝ) = 4*t-(C t r:ℝ) := by exact_mod_cast r_eq t r
  unfold P₂ Q₂ Z₂ W₂ at *
  push_cast at *
  rw [hu]
  convert hk using 3 <;> linarith only [hi]

end Broadcast.Grid.Index
