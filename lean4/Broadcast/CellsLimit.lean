import Broadcast.PlaneCopies
/-! Exact limiting density for arbitrary locally finite periodic point
sets in the plane. Count representatives in a half-open fundamental
cell. For a finite list of translated lattices we also give an upper
bound that permits coincidences. -/
open Filter Topology Finset
open scoped Classical ENNReal
noncomputable section
namespace Broadcast.Plane

variable {A B x y : Pt} {T : Set Pt} {W : Finset Pt}
def replicateCell (A B : Pt) (W : Finset Pt) : Set Pt :=
  {p | ∃ x∈W, p ∈ shift x (lattice A B)}

@[simp] theorem cell_empty (A B : Pt) : replicateCell A B ∅ = ∅ := by
  ext; simp [replicateCell]
theorem cell_insert (A B x : Pt) (W : Finset Pt) :
    replicateCell A B (insert x W) = shift x (lattice A B) ∪ replicateCell A B W := by
  ext; simp [replicateCell]

theorem cell_local (hd : det A B ≠ 0) (W : Finset Pt) : Local (replicateCell A B W) := by
  induction W using Finset.induction_on with
  | empty => simp [Local]
  | @insert x s _ ih =>
    intro n hn
    rw [cell_insert,Set.union_inter_distrib_right]
    exact ((lattice_local hd).shifted x n hn).union (ih n hn)

theorem cell_period {v : Pt} (h : v∈lattice A B) (W : Finset Pt) :
    IsPeriod (replicateCell A B W) v := by
  intro p
  simp only [replicateCell,Set.mem_ofPred_eq]
  exact exists_congr fun x => and_congr_right fun _ => lattice_period h x p

theorem cell_periodic (hd : det A B ≠ 0) (W : Finset Pt) : DoublyPeriodic (replicateCell A B W) :=
  ⟨A,B,hd,cell_period (lattice_A ..) _,cell_period (lattice_B ..) _⟩

def ratioSum (A B : Pt) (W : Finset Pt) (n : ℝ) :=
  ∑ x∈W, ratio (shift x (lattice A B)) n

theorem cell_sum (hd : det A B ≠ 0) (W : Finset Pt) :
    Tendsto (ratioSum A B W) atTop (𝓝 ((W.card:ℝ) / |det A B|)) := by
  have h : Tendsto (ratioSum A B W) atTop (𝓝 (∑ _x∈W, 1/|det A B|)) :=
    tendsto_finsetSum W fun x _ => shift_limit (lattice_local hd) (lattice_limit hd) x
  simpa [div_eq_mul_inv] using h

theorem cell_distinct (hd : det A B ≠ 0)
    (hx : x∈tile A B 0) (hy : y∈tile A B 0) (hxy : x≠y) :
    Disjoint (shift x (lattice A B)) (shift y (lattice A B)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  change y+q=x+p at he
  have hn : p≠q := by rintro rfl;exact hxy (add_right_cancel he.symm)
  simp only [tile,zero_add,Set.image_id'] at hx hy
  apply Set.disjoint_left.mp (tile_disjoint hd hp hq hn) (show p+x ∈ tile A B p from ⟨x,hx,rfl⟩)
  exact ⟨y,hy,by change q+y=p+x;rw [add_comm q,he,add_comm x]⟩

theorem ratio_cells (hd : det A B ≠ 0) (W : Finset Pt) {n : ℝ} (hn : 0≤n) :
    ratio (replicateCell A B W) n ≤ ratioSum A B W n ∧
    ((W:Set Pt) ⊆ tile A B 0 → ratio (replicateCell A B W) n = ratioSum A B W n) := by
  induction W using Finset.induction_on with
  | empty => simp [ratioSum,ratio,count]
  | @insert x s hx ih =>
    have h₁ := ih.1
    have h₂ := ih.2
    rw [cell_insert,ratioSum,Finset.sum_insert hx]
    change ratio _ n ≤ _ + ratioSum A B s n ∧ (_ → ratio _ n = _ + ratioSum A B s n)
    constructor
    · refine le_trans ?_ (add_le_add le_rfl h₁)
      rw [ratio,ratio,ratio,←add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [count,Set.union_inter_distrib_right]
      exact_mod_cast Set.ncard_union_le _ _
    · intro hs
      rw [coe_insert,Set.insert_subset_iff] at hs
      have hdis : Disjoint (shift x (lattice A B)) (replicateCell A B s) := by
        apply Set.disjoint_left.mpr
        rintro z hz ⟨y,hy,hy'⟩
        exact Set.disjoint_left.mp (cell_distinct hd hs.1 (hs.2 hy)
          (fun he => hx (he ▸ hy))) hz hy'
      rw [← h₂ hs.2,ratio,ratio,ratio,←add_div,count,Set.union_inter_distrib_right,
        Set.ncard_union_eq (hdis.mono Set.inter_subset_left Set.inter_subset_left)
          ((lattice_local hd).shifted x n hn) (cell_local hd s n hn),Nat.cast_add];rfl

theorem cell_bound (hd : det A B ≠ 0) (W : Finset Pt) :
    density (replicateCell A B W) ≤ ENNReal.ofReal ((W.card:ℝ)/|det A B|) := by
  refine le_trans ?_ (ENNReal.tendsto_ofReal (cell_sum hd W)).limsup_eq.le
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop 0] with n hn
  exact ENNReal.ofReal_le_ofReal (ratio_cells hd W hn).1

theorem cell_limit (hd : det A B ≠ 0) (hs : (W:Set Pt) ⊆ tile A B 0) :
    Tendsto (ratio (replicateCell A B W)) atTop (𝓝 ((W.card:ℝ)/|det A B|)) := by
  apply (cell_sum hd W).congr'
  filter_upwards [eventually_ge_atTop 0] with n hn
  exact ((ratio_cells hd W hn).2 hs).symm

end Broadcast.Plane
end
