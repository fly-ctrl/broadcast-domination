import Broadcast.CellsLimit
/-! A periodic local set is exactly a union of cosets indexed by
representatives in the half-open fundamental cell. -/
open Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace Broadcast.Plane
variable {T : Set Pt} {A B v : Pt}

theorem IsPeriod.combinations (ha : IsPeriod T A) (hb : IsPeriod T B) (hv : v∈lattice A B) :
    IsPeriod T v := by
  obtain ⟨i,j,rfl⟩ := mem_lattice.mp hv
  convert (ha.mult i).add (hb.mult j) using 1
  ext <;> simp [zsmul_eq_mul] <;> ring

theorem Local.in_tile (hl : Local T) (A B : Pt) : (T ∩ tile A B 0).Finite := by
  apply (hl (1+margin A B) (by linarith [margin_nn A B])).subset
  intro x hx
  have hh := tile_bound hx.2
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero,abs_le] at hh
  exact ⟨hx.1,by rw [square_mem];constructor <;> constructor <;> linarith [hh.1.1,hh.1.2,hh.2.1,hh.2.2]⟩

theorem tile_repeat (hl : Local T) (hd : det A B ≠ 0) (ha : IsPeriod T A) (hb : IsPeriod T B) :
    T=replicateCell A B (hl.in_tile A B).toFinset := by
  ext x
  constructor
  · intro hx
    obtain ⟨p,hp,u,hu,rfl⟩ := decomposition hd x
    refine ⟨mat A B u,Set.Finite.mem_toFinset _ |>.mpr ⟨?_,_,⟨u,hu,rfl⟩,zero_add _⟩,
      p,hp,add_comm _ _⟩
    exact (ha.combinations hb hp _).mp (by rwa [add_comm])
  · rintro ⟨q,hq,p,hp,rfl⟩
    exact (ha.combinations hb hp q).mpr ((Set.Finite.mem_toFinset _).mp hq).1

theorem periodic_limit (hl : Local T) (hd : det A B ≠ 0) (ha : IsPeriod T A) (hb : IsPeriod T B) :
    Tendsto (ratio T) atTop (𝓝 (((T ∩ tile A B 0).ncard:ℝ)/|det A B|)) := by
  have he : ((hl.in_tile A B).toFinset:Set Pt) ⊆ tile A B 0 := by simp
  have hh := cell_limit hd he
  rw [←tile_repeat hl hd ha hb,← Set.ncard_eq_toFinset_card _ (hl.in_tile A B)] at hh
  exact hh

theorem periodic_density (hl : Local T) (hd : det A B ≠ 0) (ha : IsPeriod T A) (hb : IsPeriod T B) :
    density T=ENNReal.ofReal (((T ∩ tile A B 0).ncard:ℝ)/|det A B|) :=
  (ENNReal.tendsto_ofReal (periodic_limit hl hd ha hb)).limsup_eq

end Broadcast.Plane
end
