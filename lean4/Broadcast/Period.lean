import Broadcast.Grid
import Mathlib.Tactic.Abel

/-! §2. Periodization with an outer margin. Towers that have the same
residue are not merged inside any receiver witness. No limiting density
or periodicity is assumed of the input. -/

open Finset
noncomputable section
namespace Broadcast.Grid

def wrap1 (n : ℕ) (x : ℤ) := (x+(n:ℤ)) % (2*(n:ℤ)) - n
def wrap (n : ℕ) (p : Pt) : Pt := (wrap1 n p.1, wrap1 n p.2)

theorem wrap_mem {n : ℕ} (hn : 0 < n) (p : Pt) : wrap n p ∈ box n := by
  have h (x : ℤ) : -(n:ℤ) ≤ wrap1 n x ∧ wrap1 n x < n := by
    have hpos : (0:ℤ) < 2*n := by omega
    unfold wrap1
    have := Int.emod_nonneg (x+n) hpos.ne'
    have := Int.emod_lt_of_pos (x+n) hpos
    omega
  exact mem_box.mpr ⟨h _,h _⟩

theorem wrap_fixed {n : ℕ} {p : Pt} (hp : p ∈ box n) : wrap n p = p := by
  rw [mem_box] at hp
  ext <;> dsimp [wrap,wrap1] <;> rw [Int.emod_eq_of_lt (by omega) (by omega)] <;> omega

@[simp] theorem wrap_wrap (n : ℕ) (p : Pt) : wrap n (wrap n p) = wrap n p := by
  simp [wrap,wrap1]

theorem wrap_add (n : ℕ) (p q : Pt) : wrap n (wrap n p + q) = wrap n (p+q) := by
  have h (x y : ℤ) : wrap1 n (wrap1 n x + y) = wrap1 n (x+y) := by
    unfold wrap1
    rw [show (x+(n:ℤ)) % (2*n) - n + y + n = (x+n) % (2*n) + y by ring,
        Int.emod_add_emod, add_right_comm x]
  exact Prod.ext (h _ _) (h _ _)

def Repeats (n : ℕ) (T : Set Pt) : Prop := ∀ p, wrap n p ∈ T ↔ p ∈ T

theorem repeats_add {n : ℕ} {T : Set Pt} (h : Repeats n T) (p q : Pt) :
    wrap n p + q ∈ T ↔ p + q ∈ T := by
  rw [← h (wrap n p + q), wrap_add, h (p+q)]

theorem sum_shift {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 0 < n)
    (f : Pt → M) (hf : ∀ p, f (wrap n p) = f p) (a : Pt) :
    ∑ p ∈ box n, f (p+a) = ∑ p ∈ box n, f p := by
  refine sum_bij' (fun p _ => wrap n (p+a)) (fun q _ => wrap n (q+ -a))
    (fun _ _ => wrap_mem hn _) (fun _ _ => wrap_mem hn _) ?_ ?_ (fun p _ => (hf _).symm)
  · intro p hp
    rw [wrap_add,add_neg_cancel_right,wrap_fixed hp]
  · intro q hq
    rw [wrap_add,neg_add_cancel_right,wrap_fixed hq]

def repeatBox (T : Set Pt) (n t : ℕ) : Set Pt :=
  {p | wrap n p ∈ (sites T (n+t)).image (wrap n)}

theorem repeatBox_repeats (T : Set Pt) (n t : ℕ) : Repeats n (repeatBox T n t) := by
  intro p
  simp [repeatBox]

theorem repeatBox_card (T : Set Pt) (n t : ℕ) :
    (sites (repeatBox T n t) n).card ≤ (sites T (n+t)).card := by
  refine le_trans (card_le_card ?_) (card_image_le (f := wrap n))
  intro p hp
  obtain ⟨hb,hp⟩ := mem_sites.mp hp
  change wrap n p ∈ (sites T (n+t)).image (wrap n) at hp
  rwa [wrap_fixed hb] at hp

theorem repeatBox_covers {T : Set Pt} {t r n : ℕ} (hn : 0 < n) (h : Covers t r T) :
    Covers t r (repeatBox T n t) := by
  intro p
  have hw := covers_iff_windows.mp h n _ (wrap_mem hn p)
  refine ⟨(sites T (n+t)).image ((p-wrap n p) + ·), ?_, ?_⟩
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    change wrap n (p - wrap n p + x) ∈ (sites T (n+t)).image (wrap n)
    rw [show p-wrap n p+x = p+(x-wrap n p) by abel, ← wrap_add n p,
        show wrap n p+(x-wrap n p) = x by abel]
    exact mem_image_of_mem _ hx
  · rw [sum_image (fun _ _ _ _ h' => add_left_cancel h')]
    refine hw.trans_eq (sum_congr rfl ?_)
    intro q _
    dsimp [power, dist]
    rw [show p.1 - (p.1-(wrap n p).1+q.1) = (wrap n p).1-q.1 by ring,
        show p.2 - (p.2-(wrap n p).2+q.2) = (wrap n p).2-q.2 by ring]

theorem from_periodic {t r : ℕ} {T : Set Pt} {c : ℝ} (hc : Covers t r T)
    (h : ∀ n : ℕ, 0 < n → ∀ S, Repeats n S → Covers t r S →
      c * (box n).card ≤ ((sites S n).card : ℝ)) : c ≤ density T := by
  apply le_density t
  intro n
  by_cases hn : 0 < n
  · refine (h n hn _ (repeatBox_repeats T n t) (repeatBox_covers hn hc)).trans ?_
    exact_mod_cast repeatBox_card T n t
  · have : n = 0 := by omega
    simp [this,box_card]

end Broadcast.Grid
end
