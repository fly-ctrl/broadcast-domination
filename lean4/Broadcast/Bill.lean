import Broadcast.Claims
import Broadcast.Probes
import Broadcast.Mass
/-! Integer pair claims. Sum first over the displacements to a fixed
receiver, then over a complete period of receivers. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid.Index

def cut (t r : ℕ) (a x : Pt) := capped t r x 0 + capped t r x a - r
def pay (t r : ℕ) (a x : Pt) := capped t r x 0 - cut t r a x

variable {t r : ℕ} {T : Set Pt} {a : Pt}

theorem cut_le (t r : ℕ) (a x : Pt) : cut t r a x ≤ capped t r x 0 := by
  have h : capped t r x a ≤ r := min_le_left ..
  unfold cut; omega
theorem pay_add (t r : ℕ) (a x : Pt) : pay t r a x + cut t r a x = capped t r x 0 :=
  Nat.sub_add_cancel (cut_le ..)

def nearTo (t : ℕ) (T : Set Pt) (x : Pt) := (diamond 0 t).filter fun d => x-d ∈ T

theorem nearTo_covers (hc : Covers t r T) (x : Pt) :
    r ≤ ∑ d ∈ nearTo t T x, capped t r d 0 := by
  obtain ⟨s,hs,h⟩ := hc x
  have he : ∑ d ∈ s.image (x-·), capped t r d 0 = ∑ q ∈ s, capped t r x q := by
    rw [sum_image (by intro _ _ _ _ h; exact sub_right_injective h)]
    simp [capped,power,dist]
  apply (total_capped h (Or.inl le_rfl)).trans
  rw [← he]
  apply total_le
  intro d hd hp
  rw [nearTo,mem_filter,mem_diamond]
  constructor
  · simp only [capped,power] at hp; omega
  · obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    simpa using hs q hq

theorem pay_at (hc : Covers t r T) (ha : IsPeriod T a) (hh : 0 < a.1+a.2) (x : Pt) :
    r ≤ ∑ d ∈ nearTo t T x, pay t r a d := by
  let s := nearTo t T x
  let u := fun d => (capped t r d 0:ℝ)
  have hs : (r:ℝ) ≤ ∑ d ∈ s, u d := by
    simpa only [s,u,← Nat.cast_sum,Nat.cast_le] using nearTo_covers hc x
  have hn (d) (hd : d ∈ s) (h : 0 < u (d-a)) : d-a ∈ s := by
    obtain ⟨_,he⟩ := mem_filter.mp hd
    rw [show x-d ∈ T ↔ _ from (ha (x-d)).symm] at he
    apply mem_filter.mpr
    constructor
    · rw [mem_diamond]
      simp only [u,Nat.cast_pos,capped,power] at h; omega
    · rwa [show x-(d-a) = x-d+a by abel]
  have hm := claims s u (·-a) (fun d => -((d.1:ℝ)+d.2))
    (by intro d _; have hr : (0:ℝ) < a.1+(a.2:ℝ) := by exact_mod_cast hh
        simp; linarith)
    (by intro; unfold u; positivity)
    (by intro d; unfold u; exact_mod_cast (min_le_left .. : capped t r d 0 ≤ r)) hs hn
  have eq (d : Pt) : claim r (u d) (u (d-a)) = (cut t r a d:ℝ) := by
    have he : capped t r (d-a) 0 = capped t r d a := by simp [capped,power,dist]
    simp only [claim,u,he,cut]
    by_cases h : r ≤ capped t r d 0 + capped t r d a
    · rw [Nat.cast_sub h,Nat.cast_add,max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,max_eq_right (sub_nonpos.mpr (by exact_mod_cast le_of_not_ge h))]
  simp only [eq,u,← Nat.cast_sum,← Nat.cast_add,Nat.cast_le] at hm
  have he : ∑ d ∈ s, capped t r d 0 = (∑ d ∈ s, pay t r a d) + ∑ d ∈ s, cut t r a d := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun d _ => (pay_add ..).symm
  rw [he] at hm
  exact Nat.le_of_add_le_add_right hm

theorem average (hc : Covers t r T) (ht : DoublyPeriodic T)
    (ha : IsPeriod T a) (hh : 0 < a.1+a.2) :
    (r:ℝ) ≤ density T * (∑ d ∈ diamond 0 t, pay t r a d : ℕ) := by
  obtain ⟨n,hn,hp⟩ := ht.square
  have bound : (box n).card * r ≤ (sites T n).card * ∑ d ∈ diamond 0 t, pay t r a d := by
    have h₁ := sum_le_sum (s:=box n) (fun x _ => pay_at hc ha hh x)
    simp only [sum_const,smul_eq_mul,nearTo,sum_filter] at h₁
    apply h₁.trans_eq
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro d _
    have he : visits T (-d) n = (sites T n).card := by
      rw [visits,← visits_zero]
      simp only [visits,add_zero]
      exact sum_shift hn (fun x => if x ∈ T then (1:ℕ) else 0) (by intro x; simp [hp x]) (-d)
    rw [← he,visits,sum_mul]
    simp [ite_mul,sub_eq_add_neg]
  have he : (0:ℝ) < (box n).card := by rw [box_card]; positivity
  rw [density_period hn hp,div_mul_eq_mul_div,le_div_iff₀ he,mul_comm]
  exact_mod_cast bound

end Broadcast.Grid.Index
end
