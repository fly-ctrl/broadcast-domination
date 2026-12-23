import Broadcast.Period
import Broadcast.Examples
/-! §§12–14. A local dual inequality, periodic cancellation, and the
passage to *all* tower sets. Every payment is nonnegative. A signed transfer
is represented by orienting it in the appropriate direction. -/
open Finset
noncomputable section
namespace Broadcast.Grid

abbrev Config := Pt → Bool

def view (X : Config) (p : Pt) : Config := fun q => X (p+q)

@[simp] theorem view_view (X : Config) (p q : Pt) :
    view (view X p) q = view X (p+q) := by
  ext z
  simp [view,add_assoc]

@[simp] theorem view_zero (X : Config) : view X 0 = X := by ext; simp [view]

open scoped Classical in
def indicator (T : Set Pt) : Config := fun p => decide (p ∈ T)

@[simp] theorem ind_true {T : Set Pt} {p : Pt} : indicator T p = true ↔ p ∈ T := by
  simp [indicator]

theorem period_view {n : ℕ} {T : Set Pt} (h : Repeats n T) (p : Pt) :
    view (indicator T) (wrap n p) = view (indicator T) p := by
  ext q
  simp [view,indicator,repeats_add h p q]

def localSig (t : ℕ) (D : Finset Pt) (X : Config) :=
  ∑ d ∈ D, if X d then power t 0 d else 0

theorem supply {t r} {T : Set Pt} (h : Covers t r T) {D : Finset Pt}
    (hd : ∀ d, 0 < power t 0 d → d ∈ D) (p : Pt) :
    r ≤ localSig t D (view (indicator T) p) := by
  classical
  obtain ⟨s,hs,hr⟩ := h p
  have he : ∀ q, power t 0 (q-p) = power t p q := by
    intro q
    simp [power, dist]
  rw [localSig, ← sum_filter]
  have hi : Set.InjOn (· - p) (s : Set Pt) := by intro i _ j _ he; exact sub_left_inj.mp he
  rw [show (∑ q ∈ s, power t p q) = ∑ d ∈ s.image (· - p), power t 0 d by
    rw [sum_image hi]; exact sum_congr rfl (fun q _ => (he q).symm)] at hr
  apply hr.trans
  apply total_le
  intro d hd' hpos
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hd'
  exact mem_filter.mpr ⟨hd _ hpos,by simp [view,hs q hq]⟩

theorem near2_complete (d : Pt) (h : 0 < power 3 0 d) : d ∈ near2 := by
  rcases d with ⟨x,y⟩
  simp [power,dist] at h
  have hx : -2 ≤ x := by omega
  have hx' : x ≤ 2 := by omega
  have hy : -2 ≤ y := by omega
  have hy' : y ≤ 2 := by omega
  interval_cases x <;> interval_cases y <;> first | decide | omega

def Supplied (t r : ℕ) (D : Finset Pt) (X : Config) :=
  ∀ p, r ≤ localSig t D (view X p)

theorem supplied_at {t r} {T : Set Pt} (h : Covers t r T) {D : Finset Pt}
    (hd : ∀ d, 0 < power t 0 d → d ∈ D) (p : Pt) :
    Supplied t r D (view (indicator T) p) := by
  intro q
  rw [view_view]
  exact supply h hd _

structure Bill where
  dir : Pt
  amount : Config → ℕ

def paid (L : List Bill) (X : Config) : ℕ := (L.map fun b => b.amount X).sum
def got (L : List Bill) (X : Config) : ℕ :=
  (L.map fun b => b.amount (view X (-b.dir))).sum

theorem paid_eq_got {n : ℕ} {T : Set Pt} (hn : 0 < n) (h : Repeats n T) (L : List Bill) :
    ∑ p ∈ box n, paid L (view (indicator T) p) =
    ∑ p ∈ box n, got L (view (indicator T) p) := by
  induction L with
  | nil => simp [paid,got]
  | cons b L ih =>
    have he := sum_shift hn (fun p => b.amount (view (indicator T) p))
      (fun p => by rw [period_view h]) (-b.dir)
    simp only [paid,got,List.map_cons,List.sum_cons,view_view,sum_add_distrib] at *
    rw [he,ih]

/-- The rule `flow` charges its source and credits its target.
The target mask is a translate of the same configuration. -/
theorem periodic_pricing {t r K W n : ℕ} {D : Finset Pt}
    (hd : ∀ d, 0 < power t 0 d → d ∈ D)
    (base flow : List Bill)
    (receiver : ∀ X, r ≤ localSig t D X → K ≤ paid base X)
    (tower : ∀ X, Supplied t r D X →
        got base X + paid flow X ≤ (if X 0 then W else 0) + got flow X)
    {T : Set Pt} (hn : 0 < n) (ht : Repeats n T) (hc : Covers t r T) :
    (box n).card*K ≤ (sites T n).card*W := by
  classical
  let V := view (indicator T)
  have hl : (box n).card*K ≤ ∑ p ∈ box n, paid base (V p) := by
    rw [← sum_const_nat (s := box n) (f := fun _ => K) (fun _ _ => rfl)]
    exact sum_le_sum fun p _ => receiver _ (supply hc hd p)
  have ht' : ∑ p ∈ box n, (got base (V p) + paid flow (V p)) ≤
      ∑ p ∈ box n, ((if V p 0 then W else 0) + got flow (V p)) :=
    sum_le_sum fun p _ => tower _ (supplied_at hc hd p)
  have he : (∑ p ∈ box n, if V p 0 then W else 0) = (sites T n).card*W := by
    rw [← sum_filter,sum_const_nat (m := W) (fun _ _ => rfl)]
    congr 2
    ext p
    simp [V,view]
  rw [sum_add_distrib,sum_add_distrib, he] at ht'
  unfold V at *
  rw [← paid_eq_got hn ht base, ← paid_eq_got hn ht flow] at ht'
  exact hl.trans (Nat.le_of_add_le_add_right ht')

theorem price_bound {t r K W : ℕ} {D : Finset Pt}
    (hd : ∀ d, 0 < power t 0 d → d ∈ D)
    (base flow : List Bill)
    (receiver : ∀ X, r ≤ localSig t D X → K ≤ paid base X)
    (tower : ∀ X, Supplied t r D X →
        got base X + paid flow X ≤ (if X 0 then W else 0) + got flow X)
    (hw : 0 < W) {T : Set Pt} (hc : Covers t r T) :
    (K:ℝ) / W ≤ delta t r := by
  apply le_delta hc
  intro S hS
  apply from_periodic hS
  intro n hn U hu hU
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity),mul_comm (K:ℝ)]
  exact_mod_cast periodic_pricing hd base flow receiver tower hn hu hU

end Broadcast.Grid
end
