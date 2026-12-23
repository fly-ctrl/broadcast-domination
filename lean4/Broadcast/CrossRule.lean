import Broadcast.GridLattice
import Broadcast.Transport
import Broadcast.Payments

/-! At strength two a periodic optimum obeys a five-point equation
at every site. Conversely the equation at the required value suffices. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid

abbrev Field := ℤ → ℤ → ℕ
def X (T : Set Pt) : Field := fun x y => if (x,y) ∈ T then 1 else 0
def cross (Y : Field) (x y : ℤ) :=
  2*Y x y + Y (x+1) y + Y (x-1) y + Y x (y+1) + Y x (y-1)

structure Rule (Y : Field) (r : ℕ) : Prop where
  binary : ∀ x y, Y x y ≤ 1
  signal : ∀ x y, cross Y x y = r

theorem near_complete (d : Pt) (h : 0 < power 2 0 d) : d ∈ near := by
  obtain ⟨x,y⟩ := d
  simp [power,dist] at h
  have hx : -1 ≤ x := by omega
  have hx' : x ≤ 1 := by omega
  have hy : -1 ≤ y := by omega
  have hy' : y ≤ 1 := by omega
  interval_cases x <;> interval_cases y <;> first | omega | decide

def raw2 (T : Set Pt) (p : Pt) := cross (X T) p.1 p.2
theorem read2 (T : Set Pt) (p : Pt) :
    localSig 2 near (view (indicator T) p) = raw2 T p := by
  obtain ⟨x,y⟩ := p
  simp [localSig,near,view,indicator,power,dist,raw2,cross,X,sub_eq_add_neg,
    ← add_assoc, Prod.ext_iff]


theorem covers2 {T : Set Pt} {r : ℕ} : Covers 2 r T ↔ ∀ p, r ≤ raw2 T p := by
  constructor
  · intro h p; rw [← read2]; exact supply h near_complete _
  · intro h p
    refine ⟨(near.filter (fun d => p+d ∈ T)).image (p+·),?_,?_⟩
    · intro q hq
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
      exact (mem_filter.mp hd).2
    · rw [sum_image (fun _ _ _ _ he => add_left_cancel he),sum_filter]
      specialize h p
      rw [← read2,localSig] at h
      simpa [view,indicator,power,dist] using h

theorem raw2_agree {T : Set Pt} {p q : Pt} (h : Agree T p q) : raw2 T p = raw2 T q := by
  rw [← read2,← read2]
  have he : view (indicator T) p = view (indicator T) q := by
    ext d; simp [view,indicator,h d]
  rw [he]

theorem raw2_sum {T : Set Pt} {n : ℕ} (hn : 0 < n) (ht : Repeats n T) :
    ∑ p ∈ box n, raw2 T p = (sites T n).card * 6 := by
  let f (p : Pt) := X T p.1 p.2
  have hf (p : Pt) : f (wrap n p) = f p := by simp [f,X,ht p]
  have he (d : Pt) : ∑ p ∈ box n, f (p+d) = (sites T n).card := by
    rw [sum_shift hn f hf]
    simpa [f,X] using tower_const n 1 T
  let g (p : Pt) := 2*f p + f (p+(1,0)) + f (p+(-1,0)) + f (p+(0,1)) + f (p+(0,-1))
  have hh : raw2 T = g := by ext p; simp [raw2,cross,g,f,sub_eq_add_neg]
  rw [hh]
  unfold g
  simp only [sum_add_distrib,← mul_sum,he]
  have hz := he 0
  simp only [add_zero] at hz
  rw [hz]; omega

theorem optimum_two {T : Set Pt} {r : ℕ} (hd : delta 2 r = (r:ℝ) / 6) (hp : DoublyPeriodic T) :
    (Covers 2 r T ∧ density T = delta 2 r) ↔ Rule (X T) r := by
  obtain ⟨n,hn,ht⟩ := hp.square
  have hpos : (0:ℝ) < (box n).card := by rw [box_card]; positivity
  rw [covers2,density_period hn ht,hd,div_eq_div_iff hpos.ne' (by norm_num),mul_comm (r:ℝ)]
  constructor
  · rintro ⟨hc,he⟩
    have ha : (sites T n).card*6 = (box n).card*r := by exact_mod_cast he
    refine ⟨fun x y => by unfold X; split <;> decide, fun x y => ?_⟩
    exact (eq_of_pointwise hn ht (fun _ => r) (raw2 T) hc (by simp) (fun _ _ h => raw2_agree h)
      (by rw [raw2_sum hn ht,ha,sum_const,smul_eq_mul]) (x,y)).symm
  · intro h
    have he (p : Pt) : raw2 T p = r := h.signal _ _
    refine ⟨fun p => (he _).ge,?_⟩
    have hh := raw2_sum hn ht
    simp only [he,sum_const,smul_eq_mul] at hh
    exact_mod_cast hh.symm

end Broadcast.Grid
end
