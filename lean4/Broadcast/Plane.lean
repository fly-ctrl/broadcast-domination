import Broadcast.Lattice

/-! Plane model and transfer to the integer grid when every tower is integral. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
noncomputable section
namespace Broadcast.Plane

def dist (p q : Pt) := |p.1 - q.1| + |p.2 - q.2|
def power (t : ℝ) (p q : Pt) := max (t - dist p q) 0

def Covers (t r : ℝ) (T : Set Pt) : Prop :=
  ∀ p, ∃ s : Finset Pt, (∀ q ∈ s, q ∈ T) ∧ r ≤ ∑ q ∈ s, power t p q

def delta (t r : ℝ) : ℝ≥0∞ := sInf {d | ∃ T, Local T ∧ Covers t r T ∧ density T = d}

theorem delta_le {t r} {T : Set Pt} (hl : Local T) (hc : Covers t r T) :
    delta t r ≤ density T :=
  sInf_le (show density T ∈ {d | ∃ S, Local S ∧ Covers t r S ∧ density S = d}
    from ⟨T,hl,hc,rfl⟩)

theorem le_delta {t r} {c : ℝ≥0∞}
    (h : ∀ S, Local S → Covers t r S → c ≤ density S) : c ≤ delta t r := by
  apply le_sInf
  rintro _ ⟨S,hS,hc,rfl⟩
  exact h S hS hc

/-- Large enough half-open windows contain every positive signal supplier. -/
theorem covers_iff_windows {t r : ℝ} {T : Set Pt} (ht : 0 ≤ t) (hl : Local T) :
    Covers t r T ↔ ∀ n (hn : 0 ≤ n), ∀ p ∈ square n,
      r ≤ ∑ q ∈ (hl (n+t) (add_nonneg hn ht)).toFinset, power t p q := by
  constructor
  · intro hc n hn p hp
    obtain ⟨s,hs,hr⟩ := hc p
    let u := (hl (n+t) (add_nonneg hn ht)).toFinset
    have hpos : ∀ q ∈ s, 0 < power t p q → q ∈ u := by
      intro q hq hh
      have hd : |p.1-q.1| + |p.2-q.2| < t := by
        simpa [power, dist, lt_max_iff, sub_pos] using hh
      exact Set.Finite.mem_toFinset _ |>.mpr ⟨hs _ hq, near_square hp
        (by linarith [abs_nonneg (p.2-q.2)]) (by linarith [abs_nonneg (p.1-q.1)])⟩
    calc
      _ ≤ _ := hr
      _ = ∑ q ∈ s.filter (fun q => 0 < power t p q), power t p q := by
          rw [sum_filter]
          exact sum_congr rfl fun q _ => by
            split
            · rfl
            · have h : 0 ≤ power t p q := le_max_right _ _
              linarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun q hq => (mem_filter.mp hq).elim (hpos q)) (fun _ _ _ => le_max_right _ _)
  · intro h p
    let n := |p.1| + |p.2| + 1
    have hn : 0 ≤ n := by unfold n; positivity
    have hp : p ∈ square n := by
      rw [square_mem]
      dsimp [n]
      constructor <;> constructor <;> linarith [neg_le_abs p.1, neg_le_abs p.2, le_abs_self p.1,
        le_abs_self p.2, abs_nonneg p.1, abs_nonneg p.2]
    exact ⟨_, fun _ hq => (Set.Finite.mem_toFinset _ |>.mp hq).1, h n hn p hp⟩

def Integral (T : Set Pt) : Prop := T ⊆ Set.range embed

def pull (T : Set Pt) := embed ⁻¹' T

theorem power_embed (t : ℕ) (p q : Grid.Pt) :
    power t (embed p) (embed q) = Grid.power t p q := by
  have hd : dist (embed p) (embed q) = (Grid.dist p q : ℝ) := by
    simp [dist, embed, Grid.dist, ← Int.cast_sub]
  rw [power, hd, Grid.power]
  rcases le_total (Grid.dist p q) t with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]

theorem covers_pull {t r : ℕ} {T : Set Pt} (hI : Integral T)
    (hc : Covers t r T) : Grid.Covers t r (pull T) := by
  classical
  intro p
  obtain ⟨s,hs,hr⟩ := hc (embed p)
  let u := s.preimage embed embed_injective.injOn
  have he : u.image embed = s := by
    ext q
    constructor
    · intro hq
      obtain ⟨q',hq',rfl⟩ := mem_image.mp hq
      exact mem_preimage.mp hq'
    · intro hq
      obtain ⟨q',rfl⟩ := hI (hs q hq)
      exact mem_image.mpr ⟨_,mem_preimage.mpr hq,rfl⟩
  refine ⟨u, fun q hq => hs _ (mem_preimage.mp hq), ?_⟩
  rw [← he, sum_image embed_injective.injOn] at hr
  simp_rw [power_embed] at hr
  exact_mod_cast hr

theorem count_pull {T : Set Pt} (hI : Integral T) (n : ℕ) :
    count T n = (Grid.sites (pull T) n).card := by
  classical
  have he : T ∩ square (n:ℝ) = ↑((Grid.sites (pull T) n).image embed) := by
    ext p
    constructor
    · rintro ⟨hp,hb⟩
      obtain ⟨q,rfl⟩ := hI hp
      exact mem_image.mpr ⟨q,Grid.mem_sites.mpr ⟨embed_box.mp hb,hp⟩,rfl⟩
    · intro h
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact ⟨(Grid.mem_sites.mp hq).2, embed_box.mpr (Grid.mem_sites.mp hq).1⟩
  rw [count, he, Set.ncard_coe_finset, card_image_of_injective _ embed_injective]

theorem lattice_pull_density {A B : Pt} (hd : det A B ≠ 0) (hI : Integral (lattice A B)) :
    Grid.density (pull (lattice A B)) = 1 / |det A B| := by
  have h := (lattice_limit hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine Tendsto.limsup_eq (h.congr' (Eventually.of_forall ?_))
  intro n
  simp [ratio, Grid.ratio, count_pull hI]

end Broadcast.Plane
end
