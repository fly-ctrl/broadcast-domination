import Broadcast.PlaneReduction
/-! The natural-valued count is used only for locally finite sets.
If one instead counts every infinite intersection as +∞, the
infimum is identical, regardless of how supply is extended outside
the locally finite class. -/
open Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace Broadcast.Plane
variable {T : Set Pt}

def countRatio (T : Set Pt) (n : ℝ) : ℝ≥0∞ :=
  if (T ∩ square n).Finite then ENNReal.ofReal (ratio T n) else ⊤
def ambientDensity (T : Set Pt) := limsup (countRatio T) atTop

theorem Local.agrees (h : Local T) : ambientDensity T=density T := by
  apply limsup_congr
  filter_upwards [eventually_ge_atTop 0] with n hn
  rw [countRatio,if_pos (h n hn)]

theorem nonlocal_top (h : ¬Local T) : ambientDensity T=⊤ := by
  unfold Local at h
  push Not at h
  obtain ⟨n,_,hn⟩ := h
  have ht : Tendsto (countRatio T) atTop (𝓝 ⊤) := by
    apply (tendsto_const_nhds (x:=(⊤:ℝ≥0∞))).congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    have hs : T ∩ square n ⊆ T ∩ square m := by
      intro x hx
      refine ⟨hx.1,?_⟩
      have hh := hx.2
      rw [square_mem] at hh ⊢
      obtain ⟨⟨_,_⟩,⟨_,_⟩⟩ := hh
      constructor <;> constructor <;> linarith
    rw [countRatio,if_neg (fun hf => hn (hf.subset hs))]
  exact ht.limsup_eq

theorem finite_density_local (h : ambientDensity T≠⊤) : Local T := by
  by_contra hn;exact h (nonlocal_top hn)

theorem ambient_delta {t r : ℝ} (P : Set Pt → Prop)
    (hp : ∀ S, Local S → (P S ↔ Covers t r S)) :
    sInf {d | ∃ S, P S ∧ ambientDensity S=d}=delta t r := by
  apply le_antisymm
  · apply le_delta
    intro S hl hc
    exact sInf_le (show density S∈{d | ∃ U, P U ∧ ambientDensity U=d} from
      ⟨S,(hp S hl).mpr hc,hl.agrees⟩)
  · apply le_sInf
    rintro _ ⟨S,hs,rfl⟩
    by_cases hl : Local S
    · rw [hl.agrees];exact delta_le hl ((hp S hl).mp hs)
    rw [nonlocal_top hl];exact le_top

end Broadcast.Plane
end
