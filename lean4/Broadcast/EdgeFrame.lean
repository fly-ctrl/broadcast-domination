import Broadcast.TwistFees
import Broadcast.Admissible
/-! A frame records distances from a pivot to the four sides.
It is useful even if a change of pivot takes us outside the board. -/
namespace Broadcast.Board.EdgeCost
open Grid Branch

structure Frame where
  L : ℤ
  R : ℤ
  B : ℤ
  U : ℤ

def Inside (d : Frame) (p : Pt) :=
  -d.L ≤ p.1 ∧ p.1 ≤ d.R ∧ -d.B ≤ p.2 ∧ p.2 ≤ d.U
instance (d : Frame) (p : Pt) : Decidable (Inside d p) := by
  unfold Inside; infer_instance

def Regular (d : Frame) := Inside d 0 ∧ 7 ≤ d.L+d.R ∧ 7 ≤ d.B+d.U
def move (d : Frame) (p : Pt) : Frame := ⟨d.L+p.1,d.R-p.1,d.B+p.2,d.U-p.2⟩
def turn (g : Bool) (d : Frame) : Frame :=
  bif g then ⟨d.B,d.U,d.L,d.R⟩ else ⟨d.R,d.L,d.B,d.U⟩

def sign (l r : ℤ) : ℤ := (if l=0 then 1 else 0) - (if r=0 then 1 else 0)
def tag (d : Frame) : Pt := (sign d.L d.R,sign d.B d.U)

def FitsBoard (d : Frame) (X : Config) :=
  (∀ p, X p=true → Inside d p) ∧ ∀ p, Inside d p → 3 ≤ sig3 (bits (view X p))

theorem tag_ok (d : Frame) : Tagged (tag d) := by
  have hs (l r : ℤ) : -1 ≤ sign l r ∧ sign l r ≤ 1 := by
    unfold sign; split_ifs <;> omega
  exact ⟨(hs _ _).1,(hs _ _).2,hs _ _⟩

@[simp] theorem turn_inside (g : Bool) (d : Frame) (p : Pt) :
    Inside (turn g d) (twist g p) ↔ Inside d p := by
  cases g <;> simp [Inside,turn,twist] <;> omega

theorem turn_regular {d : Frame} (hd : Regular d) (g : Bool) : Regular (turn g d) := by
  cases g <;> simp [Regular,Inside,turn] at * <;> omega

theorem turn_move (g : Bool) (d : Frame) (p : Pt) :
    move (turn g d) (twist g p) = turn g (move d p) := by
  cases g <;> simp [turn,move,twist,sub_eq_add_neg]

theorem tag_turn (g : Bool) (d : Frame) :
    tag (turn g d) = twist g (tag d) := by
  cases g <;> simp [tag,sign,turn,twist] <;> constructor <;> rfl

theorem move_inside (d : Frame) (p q : Pt) :
    Inside (move d p) q ↔ Inside d (p+q) := by
  simp [Inside,move]; omega

theorem sig_twist (X : Config) (g : Bool) : sig3 (bits (X ∘ twist g))=sig3 (bits X) := by
  have he (i w : ℕ) : contribution (bits (X ∘ twist g)) i w =
    contribution (bits X) (wire g i) w := by simp [contribution,wire_bit]
  simp only [sig3,he]
  cases g <;> simp [wire,wiring] <;> ac_rfl

theorem turn_fits {d : Frame} {X : Config} (h : FitsBoard d X) (g : Bool) :
    FitsBoard (turn g d) (X ∘ twist g) := by
  constructor
  · intro p hp
    simpa using (turn_inside g d (twist g p)).mpr (h.1 _ hp)
  · intro p hp
    have hi : Inside d (twist g p) := (turn_inside g d _).mp (by simpa)
    have hh := twist_view g X (twist g p)
    rw [twist_twist] at hh
    rw [hh,sig_twist]
    exact h.2 _ hi

theorem allowed_frame {d : Frame} {X : Config} (h : FitsBoard d X) (p : Pt) :
    Allowed (tag (move d p)) (bits (view X p)) := by
  intro i _ hi
  have hv := (move_inside d p (pos i)).mpr (h.1 _ hi)
  have hstep (a b u : ℤ) (h₁ : -a ≤ u) (h₂ : u ≤ b) : 0 ≤ sign a b * u := by
    unfold sign
    split_ifs <;> simp <;> omega
  rw [fits,decide_eq_true_eq]
  exact ⟨hstep _ _ _ hv.1 hv.2.1,hstep _ _ _ hv.2.2.1 hv.2.2.2⟩

def billAt (d : Frame) (X : Config) (i : ℕ) : ℕ :=
  if Inside d (-pos i) then quote (tag (move d (-pos i))) i (view X (-pos i)) else 0

def outlay (d : Frame) (X : Config) : ℕ := (dirs.map (billAt d X)).sum

theorem turn_outlay (g : Bool) (d : Frame) (X : Config) :
    outlay (turn g d) (X ∘ twist g) = outlay d X := by
  unfold outlay
  rw [← ((dirs_perm g).map (billAt _ _)).sum_eq,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply,billAt,wire_pos,← twist_neg,turn_inside,turn_move,
    tag_turn,twist_view,twist_quote (tag_ok _) hi]

end Broadcast.Board.EdgeCost
