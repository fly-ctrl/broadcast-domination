import Broadcast.Linear

/-! A certificate is a complete four-way tree. Selection deletes the
chosen index. The unused tents can only help. At a leaf the multiplier
of each selected projection is between zero and the denominator. -/
namespace Broadcast.Linear
open Form

def mix : List Form → List ℕ → Form
  | a::as, n::ns => times n a + mix as ns
  | _, _ => 0

def Holds (v : Point) (A : List Form) := ∀ a ∈ A, 0 ≤ a.val v
noncomputable def load (v : Point) (B : List Form) := (B.map fun a => max (a.val v) 0).sum
noncomputable def light (v : Point) (S : List Tent) := (S.map fun c => c.val v).sum

theorem mix_nn (v : Point) {A : List Form} (w : List ℕ) (h : Holds v A) :
    0 ≤ (mix A w).val v := by
  induction A generalizing w with
  | nil => cases w <;> simp [mix]
  | cons a as ih =>
    cases w with
    | nil => simp [mix]
    | cons i w =>
      rw [mix,Form.add,Form.mul]
      exact add_nonneg (mul_nonneg (by simp) (h a (by simp))) (ih w fun a ha => h a (by simp [ha]))

theorem load_nn (v : Point) (B : List Form) : 0 ≤ load v B := by
  apply List.sum_nonneg
  intro _ h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact le_max_right ..

theorem light_nn (v : Point) (S : List Tent) : 0 ≤ light v S := by
  apply List.sum_nonneg
  intro _ h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact a.nonneg _

theorem mix_bound (v : Point) (B : List Form) {d : ℕ} {w : List ℕ}
    (h : (w.all (fun k => decide (k ≤ d))) = true) :
    (mix B w).val v ≤ d*load v B := by
  induction B generalizing w with
  | nil => cases w <;> simp [mix,load]
  | cons a as ih =>
    cases w with
    | nil =>
      simp only [mix,Form.zero]
      exact mul_nonneg (by positivity) (load_nn ..)
    | cons i w =>
      rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
      rw [mix,Form.add,Form.mul,Int.cast_natCast]
      have h₁ : (i:ℝ)*a.val v ≤ d * max (a.val v) 0 :=
        (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity : (0:ℝ) ≤ i)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast h.1 : (i:ℝ) ≤ d) (le_max_right ..))
      simpa only [load,List.map_cons,List.sum_cons,mul_add] using add_le_add h₁ (ih h.2)

def dual (A B : List Form) (target : Form) (d : ℕ) (u w : List ℕ) : Bool :=
  decide (0 < d) && w.all (fun k => decide (k ≤ d)) &&
    decide (mix B w = times d target + mix A u)

theorem dual_sound {v : Point} {A B : List Form} {target : Form} {d : ℕ} {u w : List ℕ}
    (h : dual A B target d u w = true) (ha : Holds v A) : target.val v ≤ load v B := by
  simp only [dual,Bool.and_eq_true,decide_eq_true_eq] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by exact_mod_cast h.1.1)
  have hb := mix_bound v B h.1.2
  rw [h.2,Form.add,Form.mul,Int.cast_natCast] at hb
  exact le_trans (le_add_of_nonneg_right (mix_nn v u ha)) hb

def takeOne : List Tent → ℕ → Option (Tent × List Tent)
  | [], _ => none
  | c::cs, 0 => some (c,cs)
  | c::cs, i+1 => (takeOne cs i).map fun p => (p.1,c::p.2)

theorem take_sound {S R : List Tent} {i : ℕ} {c : Tent}
    (h : takeOne S i = some (c,R)) (v : Point) : light v S = c.val v + light v R := by
  induction S generalizing i R with
  | nil => simp [takeOne] at h
  | cons a as ih =>
    cases i with
    | zero => simp [takeOne] at h; obtain ⟨rfl,rfl⟩ := h; simp [light]
    | succ i =>
      rw [takeOne,Option.map_eq_some_iff] at h
      obtain ⟨⟨b,bs⟩,hb,hb'⟩ := h
      simp only [Prod.mk.injEq] at hb'
      obtain ⟨rfl,rfl⟩ := hb'
      have he := ih hb
      simp only [light,List.map_cons,List.sum_cons] at he ⊢
      rw [he,add_left_comm]

inductive Proof where
  | leaf (d : ℕ) (u w : List ℕ)
  | cut (i : ℕ) (a b c d : Proof)

def check (A : List Form) (target : Form) : List Tent → List Form → Proof → Bool
  | _, B, .leaf d u w => dual A B target d u w
  | S, B, .cut i a b c d =>
    match takeOne S i with
    | none => false
    | some (f,R) =>
        check A target R (f.a::B) a && check A target R (f.b::B) b &&
        check A target R (f.c::B) c && check A target R (f.d::B) d

theorem sound {v : Point} {A B : List Form} {target : Form} {S : List Tent} {p : Proof}
    (h : check A target S B p = true) (ha : Holds v A) :
    target.val v ≤ load v B + light v S := by
  induction p generalizing S B with
  | leaf d u w => exact (dual_sound h ha).trans (le_add_of_nonneg_right (light_nn ..))
  | cut i a b c d ia ib ic id =>
    rw [check] at h
    cases he : takeOne S i with
    | none => simp [he] at h
    | some z =>
      obtain ⟨f,R⟩ := z
      simp only [he,Bool.and_eq_true] at h
      rw [take_sound he v,← add_assoc,add_comm (load v B)]
      have h₀ (u : Form) : load v (u::B) = max (u.val v) 0 + load v B := by simp [load]
      rcases f.cases v with e|e|e|e
      · rw [e,← h₀]; exact ia h.1.1.1
      · rw [e,← h₀]; exact ib h.1.1.2
      · rw [e,← h₀]; exact ic h.1.2
      · rw [e,← h₀]; exact id h.2

theorem verified {v : Point} {A : List Form} {target : Form} {S : List Tent} {p : Proof}
    (h : check A target S [] p = true) (ha : Holds v A) :
    target.val v ≤ light v S := by simpa [load] using sound h ha

end Broadcast.Linear
