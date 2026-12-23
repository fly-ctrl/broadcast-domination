import Broadcast.Base

/-! §§1–2. Integer-grid model, with upper density on half-open squares.
A lower bound on a nonnegative locally supported sum is equivalently witnessed
by a finite subset. See `covers_iff_windows` for the full-window formulation. -/

open Filter Topology Finset
namespace Broadcast.Grid

abbrev Pt := ℤ × ℤ

def dist (p q : Pt) : ℕ := (p.1 - q.1).natAbs + (p.2 - q.2).natAbs

def power (t : ℕ) (p q : Pt) : ℕ := t - dist p q

def Covers (t r : ℕ) (T : Set Pt) : Prop :=
  ∀ p, ∃ s : Finset Pt, (∀ q ∈ s, q ∈ T) ∧ r ≤ ∑ q ∈ s, power t p q

noncomputable def box (n : ℕ) : Finset Pt :=
  Ico (-(n:ℤ)) n ×ˢ Ico (-(n:ℤ)) n

theorem mem_box {p : Pt} {n : ℕ} :
    p ∈ box n ↔ (-(n:ℤ) ≤ p.1 ∧ p.1 < n) ∧ (-(n:ℤ) ≤ p.2 ∧ p.2 < n) := by
  simp [box]

theorem box_card (n : ℕ) : (box n).card = 4 * n^2 := by
  rw [box, card_product, Int.card_Ico]
  have : ((n:ℤ) - -(n:ℤ)).toNat = 2*n := by omega
  rw [this]
  ring

noncomputable section
open scoped Classical

def sites (T : Set Pt) (n : ℕ) := (box n).filter fun p => p ∈ T

@[simp] theorem mem_sites {T : Set Pt} {n : ℕ} {p : Pt} :
    p ∈ sites T n ↔ p ∈ box n ∧ p ∈ T := by simp [sites]

def ratio (T : Set Pt) (n : ℕ) : ℝ :=
  ((sites T n).card : ℝ) / (4 * (n:ℝ)^2)

def density (T : Set Pt) : ℝ := limsup (ratio T) atTop

def delta (t r : ℕ) : ℝ := sInf {d | ∃ T, Covers t r T ∧ density T = d}

theorem in_larger {n k : ℕ} {p q : Pt} (hp : p ∈ box n) (h : dist p q ≤ k) :
    q ∈ box (n+k) := by
  rw [mem_box] at hp ⊢
  unfold dist at h
  push_cast
  omega

theorem total_le {s u : Finset Pt} {f : Pt → ℕ}
    (h : ∀ q ∈ s, 0 < f q → q ∈ u) : ∑ q ∈ s, f q ≤ ∑ q ∈ u, f q := by
  classical
  calc
    _ = ∑ q ∈ s.filter (fun q => 0 < f q), f q := by
      rw [sum_filter]
      exact sum_congr rfl fun q _ => by split <;> omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun q hq => (mem_filter.mp hq).elim (h q)) (by intros; omega)

theorem covers_iff_windows {t r : ℕ} {T : Set Pt} : Covers t r T ↔
    ∀ n, ∀ p ∈ box n, r ≤ ∑ q ∈ sites T (n+t), power t p q := by
  constructor
  · intro hc n p hp
    obtain ⟨s,hs,hr⟩ := hc p
    refine hr.trans (total_le ?_)
    intro q hq h
    exact mem_sites.mpr ⟨in_larger hp (by unfold power at h; omega), hs q hq⟩
  · intro h p
    let n := p.1.natAbs + p.2.natAbs + 1
    have hp : p ∈ box n := by rw [mem_box]; dsimp [n]; omega
    exact ⟨_, fun _ hq => (mem_sites.mp hq).2, h n p hp⟩

theorem ratio_nonneg (T : Set Pt) (n : ℕ) : 0 ≤ ratio T n := by
  unfold ratio
  positivity

theorem ratio_bound (T : Set Pt) : IsBoundedUnder (· ≤ ·) atTop (ratio T) := by
  apply isBoundedUnder_of_eventually_le (a := (1:ℝ))
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [ratio, div_le_iff₀ (by positivity), one_mul]
  have h := card_le_card (filter_subset (fun p => p ∈ T) (box n))
  rw [box_card] at h
  exact_mod_cast h

theorem density_nonneg (T : Set Pt) : 0 ≤ density T := by
  apply le_limsup_of_le (ratio_bound T)
  intro b h
  obtain ⟨i,hi⟩ := h.exists
  exact (ratio_nonneg T i).trans hi

theorem delta_le {t r} {T : Set Pt} (hc : Covers t r T) : delta t r ≤ density T := by
  apply csInf_le _ (show density T ∈ {d | ∃ S, Covers t r S ∧ density S = d} from ⟨T,hc,rfl⟩)
  exact ⟨0, fun d ⟨S,_,he⟩ => he ▸ density_nonneg S⟩

theorem le_delta {t r} {c : ℝ} {T : Set Pt} (hc : Covers t r T)
    (h : ∀ S, Covers t r S → c ≤ density S) : c ≤ delta t r := by
  apply le_csInf (show {d | ∃ S, Covers t r S ∧ density S = d}.Nonempty from
    ⟨density T,T,hc,rfl⟩)
  rintro _ ⟨S,hS,rfl⟩
  exact h S hS

theorem feasible {t r : ℕ} (h : r ≤ t) : Covers t r Set.univ := by
  intro p
  exact ⟨{p}, by simp, by simpa [power, dist]⟩

private theorem edge_limit (k : ℕ) :
    Tendsto (fun n : ℕ => (1 + (k:ℝ)/n)^2) atTop (𝓝 (1:ℝ)) := by
  have h : Tendsto (fun n : ℕ => (k:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using ((tendsto_const_nhds (x := (1:ℝ))).add h).pow 2

/-- A fixed margin in the counting inequality vanishes in the limit. -/
theorem density_le {T : Set Pt} {c : ℝ} (k : ℕ)
    (h : ∀ n, ((sites T n).card : ℝ) ≤ c * (box (n+k)).card) :
    density T ≤ c := by
  have lim : Tendsto (fun n : ℕ => c * (1 + (k:ℝ)/n)^2) atTop (𝓝 c) := by
    simpa using (edge_limit k).const_mul c
  have hb : IsBoundedUnder (· ≥ ·) atTop (ratio T) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall (ratio_nonneg T))⟩
  refine (limsup_le_limsup (u := ratio T) ?_ hb.isCoboundedUnder_le lim.isBoundedUnder_le).trans_eq lim.limsup_eq
  filter_upwards [eventually_gt_atTop 0] with n hn
  change ratio T n ≤ _
  rw [ratio, div_le_iff₀ (by positivity)]
  have he := h n
  rw [box_card] at he
  push_cast at he
  refine he.trans_eq ?_
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp

theorem le_density {T : Set Pt} {c : ℝ} (k : ℕ)
    (h : ∀ n, c * (box n).card ≤ ((sites T (n+k)).card : ℝ)) :
    c ≤ density T := by
  have lim : Tendsto (fun n : ℕ => c / (1 + (k:ℝ)/n)^2) atTop (𝓝 c) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := c)).div (edge_limit k) (by norm_num)
  apply le_limsup_of_le (ratio_bound T)
  intro b hb
  apply le_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0, (tendsto_add_atTop_nat k).eventually hb] with n hn hn'
  refine le_trans ?_ (show ratio T (n+k) ≤ b from hn')
  rw [ratio, le_div_iff₀ (by positivity)]
  have he := h n
  rw [box_card] at he
  push_cast at he ⊢
  refine le_trans (le_of_eq ?_) he
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp

end
end Broadcast.Grid
