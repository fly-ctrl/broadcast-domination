import Broadcast.PositiveCopies
import Broadcast.LongPlane
import Broadcast.Single
/-! General real period lattices, with no axis or commensurability
assumptions. Copy a prescribed patch into a near-optimal window. -/
open Finset Filter Topology
noncomputable section
namespace Broadcast.Plane

def IsPeriod (T : Set Pt) (v : Pt) := ∀ p, p+v ∈ T ↔ p ∈ T
def DoublyPeriodic (T : Set Pt) := ∃ u v, det u v ≠ 0 ∧ IsPeriod T u ∧ IsPeriod T v

variable {T : Set Pt} {u v p : Pt} {t r : ℝ}

theorem IsPeriod.neg (h : IsPeriod T u) : IsPeriod T (-u) := by
  intro p
  simpa using (h (p + -u)).symm

theorem IsPeriod.add (h : IsPeriod T u) (h' : IsPeriod T v) : IsPeriod T (u+v) := by
  intro p
  rw [← add_assoc,h',h]

theorem IsPeriod.mult (h : IsPeriod T u) (i : ℤ) : IsPeriod T (i • u) := by
  induction i using Int.induction_on with
  | zero => simp [IsPeriod]
  | succ i ih => rw [add_smul,one_smul]; exact ih.add h
  | pred i ih => rw [sub_smul,one_smul,sub_eq_add_neg]; exact ih.add h.neg

theorem lattice_period (hv : v ∈ lattice p u) (x : Pt) :
    IsPeriod (shift x (lattice p u)) v := by
  intro q
  constructor
  · rintro ⟨w,hw,he⟩
    exact ⟨_,lattice_add hw (lattice_neg hv),by change x+w=q+v at he; change x+(w+ -v)=q; rw [← add_assoc,he]; simp⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨_,lattice_add hw hv,by rw [add_assoc]⟩

theorem Single.periodic (h : Single T) : DoublyPeriodic T := by
  obtain ⟨p,u,v,hd,rfl⟩ := h
  exact ⟨u,v,hd,lattice_period (lattice_A ..) p,lattice_period (lattice_B ..) p⟩

theorem copies (h : DoublyPeriodic T) (p : Pt) :
    ∃ R : Set Pt, Local R ∧ (∀ z ∈ R, IsPeriod T (z-p)) ∧
      ∃ a : ℝ, 0<a ∧ Tendsto (ratio R) atTop (𝓝 a) := by
  obtain ⟨u,v,hd,hu,hv⟩ := h
  refine ⟨shift p (lattice u v),(lattice_local hd).shifted p,?_,
    _,one_div_pos.mpr (abs_pos.mpr hd),shift_limit (lattice_local hd) (lattice_limit hd) p⟩
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨i,j,rfl⟩ := mem_lattice.mp hw
  rw [add_sub_cancel_left]
  convert (hu.mult i).add (hv.mult j) using 1
  ext <;> simp [zsmul_eq_mul] <;> ring

structure LongOpt (t r : ℝ) (T : Set Pt) : Prop where
  hr : 0 < r
  hd : 80*r ≤ 2*t-r
  hl : Local T
  hc : Covers t r T
  periodic : DoublyPeriodic T
  optimal : density T = delta t r

structure Patch (T : Set Pt) (p : Pt) (B : ℝ) (S Z : Finset Pt) : Prop where
  sub : Z ⊆ S
  towers : ∀ q ∈ S, q ∈ T
  period : ∀ q ∈ Z, IsPeriod T (q-p)
  copy : ∀ q ∈ Z, ∀ y ∈ T, dist p y ≤ B → y+(q-p) ∈ S

namespace LongOpt
variable (h : LongOpt t r T)
include h

theorem window (hp : p ∈ T) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ n : ℝ, 0 < n ∧ ∃ S Z : Finset Pt, Patch T p B S Z ∧
      (∀ y ∈ square (n+14*r), r ≤ ∑ q ∈ S, power t y q) ∧
      40*((S.card:ℝ)*((2*t-r)^2+r^2/4)-8*n^2) < (Z.card:ℝ)*ε := by
  obtain ⟨R,hl,hR,a,ha,hz⟩ := copies h.periodic p
  let k := 14*r+t+B
  have hr := h.hr
  have ht : 0<t := by linarith only [h.hd,hr]
  have hk : 0 ≤ k := by unfold k; positivity
  obtain ⟨n,hn,hh⟩ := recurrent (by positivity) hε (h.optimal.trans (exact_A hr h.hd)) ha hz hk
  let hf := h.hl (n+k) (by positivity)
  let hg := hl n hn.le
  rw [count,count,Set.ncard_eq_toFinset_card _ hf,Set.ncard_eq_toFinset_card _ hg] at hh
  have hz' (q : Pt) (hq : q ∈ hg.toFinset) := hg.mem_toFinset.mp hq
  have hc (q : Pt) (hq : q ∈ hg.toFinset) (y : Pt) (hy : y ∈ T) (hb : dist p y ≤ B) :
      y+(q-p) ∈ hf.toFinset := by
    obtain ⟨hu,hv⟩ := hz' _ hq
    refine hf.mem_toFinset.mpr ⟨(hR _ hu y).mpr hy,near_square hv ?_ ?_⟩
    · simp only [Prod.fst_add,Prod.fst_sub]
      rw [show q.1-(y.1+(q.1-p.1))=p.1-y.1 by ring]
      unfold k; unfold dist at hb; linarith only [hb,ht,hr,abs_nonneg (p.2-y.2)]
    · simp only [Prod.snd_add,Prod.snd_sub]
      rw [show q.2-(y.2+(q.2-p.2))=p.2-y.2 by ring]
      unfold k; unfold dist at hb; linarith only [hb,ht,hr,abs_nonneg (p.1-y.1)]
  refine ⟨n,hn,hf.toFinset,hg.toFinset,⟨?_,fun _ hu => (hf.mem_toFinset.mp hu).1,
    fun q hq => hR q (hz' q hq).1,hc⟩,?_,hh⟩
  · intro q hq
    simpa using hc q hq p hp (by simpa [dist] using hB)
  · intro y hy
    apply le_trans ((covers_iff_windows ht.le h.hl).mp h.hc _ (by positivity) y hy)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => le_max_right _ _)
    intro q hq
    obtain ⟨hu,hv⟩ := Set.Finite.mem_toFinset _ |>.mp hq
    refine hf.mem_toFinset.mpr ⟨hu,?_⟩
    rw [square_mem] at hv ⊢
    unfold k
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

end LongOpt
end Broadcast.Plane
end
