import Broadcast.LineCounts
/-! Prescribed line sizes expressed on just one finite square.
One may start with an arbitrary subset and periodically extend it. -/
namespace Broadcast.Text
open Grid
variable {n t k : ℕ} {S T : Set Z}

def equalSizes (n k : ℕ) (S : Set Z) : Prop :=
  ∀ c : ℤ, lines n S (fun p => p.1) c=k ∧ lines n S (fun p => p.2) c=k ∧
    lines n S (fun p => p.1+p.2) c=k ∧ lines n S (fun p => p.1-p.2) c=k

theorem lines_congr (h : ∀ p∈board n n, p∈S ↔ p∈T) (f : Z → ℤ) (c : ℤ) :
    lines n S f c=lines n T f c := by
  unfold lines
  apply congrArg Set.ncard
  ext p
  exact and_congr_right fun hp => and_congr_left fun _ => h p hp

theorem sizes_congr (h : ∀ p∈board n n, p∈S ↔ p∈T) :
    equalSizes n k S ↔ equalSizes n k T := by
  simp only [equalSizes,lines_congr h]

theorem sizes_iff (hn : 0<n) (hp : AxisPeriods n T) : equalSizes n k T ↔ HasCounts n k T := by
  constructor
  · intro h
    refine ⟨hp,?_⟩
    intro d hd p
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact (param_count dy hn hp p).trans (h _).2.1
    · exact (param_count dx hn hp p).trans (h _).1
    · exact (param_count dplus hn hp p).trans (h _).2.2.1
    · exact (param_count dminus hn hp p).trans (h _).2.2.2
  · rintro ⟨_,h⟩ c
    refine ⟨?_,?_,?_,?_⟩
    · exact (param_count dx hn hp (c,0)).symm.trans (h _ (by decide) _)
    · exact (param_count dy hn hp (0,c)).symm.trans (h _ (by decide) _)
    · simpa using (param_count dplus hn hp (c,0)).symm.trans (h _ (by decide) _)
    · simpa using (param_count dminus hn hp (c,0)).symm.trans (h _ (by decide) _)

theorem prescribed (ht : 3≤t) (k : ℕ) :
    (∃ S⊆board (2*t) (2*t), equalSizes (2*t) k S) ↔ k≤2*t ∧ Nat.gcd 6 (2*t) ∣ k := by
  rw [←prescribed_counts ht]
  constructor
  · rintro ⟨S,_,h⟩
    let T := residue (2*t) ⁻¹' S
    have hp : AxisPeriods (2*t) T := by
      constructor <;> intro p <;> simp [T,residue]
    refine ⟨T,(sizes_iff (by omega) hp).mp ((sizes_congr ?_).mp h)⟩
    intro p hy
    rw [board_eq] at hy
    change p∈S ↔ residue (2*t) p∈S
    rw [residue_fixed hy]
  · rintro ⟨T,h⟩
    refine ⟨T ∩ board (2*t) (2*t),Set.inter_subset_right,?_⟩
    exact (sizes_congr (S:=T ∩ board (2*t) (2*t)) (T:=T) (fun _ hp => ⟨fun h => h.1,fun h => ⟨h,hp⟩⟩)).mpr
      ((sizes_iff (by omega) h.1).mpr h)

end Broadcast.Text
