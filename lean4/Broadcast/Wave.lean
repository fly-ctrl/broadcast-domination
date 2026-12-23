import Broadcast.Lines
import Mathlib.Tactic.LinearCombination

/-! A finite summation-by-parts identity. The difference of the
horizontal and vertical neighbour sums is supported on the axes.
All signs below refer to the unrotated grid. -/
open Finset
noncomputable section
namespace Broadcast.Spectrum
open Raw Grid

def ex : Pt := (1,0)
def ey : Pt := (0,1)
def rim (t : ℕ) := Icc (-(t:ℤ)) (t:ℤ)
def edge (t : ℕ) (i : ℤ) := if i.natAbs = t then (1:ℕ) else 2
def grad (F : Array2) (p : Pt) := F (p+ex)+F (p+ -ex)-(F (p+ey)+F (p+ -ey))
def probe (t : ℕ) (g : ℤ → ℂ) := ∑ i ∈ rim t, (edge t i:ℂ)*g i

theorem diamond_eq (t : ℕ) {p : Pt} :
    p ∈ diamond 0 t ↔ p.1.natAbs+p.2.natAbs ≤ t := by simp [Grid.dist]

theorem delta_key (t : ℕ) (v : Pt) : kernel t v = t-(v.1.natAbs+v.2.natAbs) := by
  simp [kernel,power,Grid.dist]

theorem mask_ident {t : ℕ} {p : Pt} (h : p ∈ diamond 0 t) :
    kernel t (p-ex) + kernel t (p- -ex) + (if p.1=0 then edge t p.2 else 0) =
    kernel t (p-ey) + kernel t (p- -ey) + (if p.2=0 then edge t p.1 else 0) := by
  rw [diamond_eq] at h
  simp only [delta_key,ex,ey,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    add_zero,sub_zero,sub_neg_eq_add,edge]
  split_ifs <;> omega

theorem change_var {t : ℕ} (d : Pt) (hd : d ∈ diamond 0 1) (F : Array2) :
    (∑ v ∈ radius t, (kernel t v:ℂ)*F (v+d)) =
    ∑ p ∈ diamond 0 t, (kernel t (p-d):ℂ)*F p := by
  rw [diamond_eq] at hd
  have he (z : Pt) : kernel t z ≠ 0 → z.1.natAbs+z.2.natAbs < t := by
    rw [delta_key]; omega
  apply sum_bij_ne_zero (fun v _ _ => v+d)
  · intro v _ hh
    have hv := he v (fun hz => by simp [hz] at hh)
    rw [diamond_eq]
    dsimp; omega
  · exact fun _ _ _ _ _ _ he => add_right_cancel he
  · intro p _ hh
    have hp := he (p-d) (fun hz => by simp [hz] at hh)
    have hs : p-d ∈ radius t := by rw [radius,diamond_eq]; omega
    exact ⟨p-d,hs,by simpa using hh,sub_add_cancel p d⟩
  · intros; simp

theorem axis_probe (t : ℕ) (F : Array2) :
    (∑ p ∈ diamond 0 t, if p.2=0 then (edge t p.1:ℂ)*F p else 0)
      = probe t (fun i => F (i,0)) ∧
    (∑ p ∈ diamond 0 t, if p.1=0 then (edge t p.2:ℂ)*F p else 0)
      = probe t (fun i => F (0,i)) := by
  constructor
  · rw [← sum_filter,probe]
    symm
    apply sum_bij (fun i _ => (i,(0:ℤ)))
    · intro i hi; rw [rim,mem_Icc] at hi; rw [mem_filter,diamond_eq]; dsimp; omega
    · exact fun _ _ _ _ he => congrArg Prod.fst he
    · rintro ⟨x,y⟩ h; simp only [mem_filter,diamond_eq] at h
      exact ⟨x,mem_Icc.mpr (by omega),by simp [h.2]⟩
    · intros; rfl
  · rw [← sum_filter,probe]
    symm
    apply sum_bij (fun i _ => ((0:ℤ),i))
    · intro i hi; rw [rim,mem_Icc] at hi; rw [mem_filter,diamond_eq]; dsimp; omega
    · exact fun _ _ _ _ he => congrArg Prod.snd he
    · rintro ⟨x,y⟩ h; simp only [mem_filter,diamond_eq] at h
      exact ⟨y,mem_Icc.mpr (by omega),by simp [h.2]⟩
    · intros; rfl

theorem wave (t : ℕ) (F : Array2) :
    (∑ v ∈ radius t, (kernel t v:ℂ)*grad F v) =
      probe t (fun i => F (i,0)) - probe t (fun i => F (0,i)) := by
  simp only [grad,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib]
  have h₁ := (axis_probe t F).1
  have h₂ := (axis_probe t F).2
  rw [change_var _ (by decide) F,change_var _ (by decide) F,
    change_var _ (by decide) F,change_var _ (by decide) F,← h₁,← h₂]
  rw [sub_eq_sub_iff_add_eq_add,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have he := congrArg (fun n : ℕ => (n:ℂ)*F p) (mask_ident hp)
  conv_rhs => rw [add_comm]
  simpa only [Nat.cast_add,Nat.cast_ite,Nat.cast_zero,add_mul,ite_mul,zero_mul] using he

end Broadcast.Spectrum
end
