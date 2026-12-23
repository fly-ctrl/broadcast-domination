import Broadcast.Fixed
/-! Upper density of centers which fail to agree with a model.
Periodize a larger square. No receiver pays twice when the period is small. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid
open Packed

variable {n w t r s k : ℕ} {T U : Set Pt}

theorem wrap_inside {x y : ℤ}
    (hx : -(n:ℤ)-2*t ≤ x ∧ x < n+2*(t:ℤ)) (hy : -(n:ℤ) ≤ y ∧ y < n)
    (he : wrap1 (n+t) x = wrap1 (n+t) y) : x=y := by
  have h : x + (↑(n+t:ℕ) : ℤ) ≡ y + (↑(n+t:ℕ) : ℤ) [ZMOD 2*(↑(n+t:ℕ) : ℤ)] :=
    sub_left_inj.mp he
  have hd := Int.modEq_iff_dvd.mp h
  have hh := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

theorem repeat_interior {x : Pt} (hx : x ∈ box n) :
    x ∈ repeatBox T (n+t) t ↔ x ∈ T := by
  constructor
  · intro hh
    obtain ⟨y,hy,he⟩ := mem_image.mp hh
    obtain ⟨hb,hm⟩ := mem_sites.mp hy
    rw [mem_box] at hx hb
    have ha : y = x := Prod.ext
      (wrap_inside (n:=n) (t:=t) (by omega) hx.1 (congrArg Prod.fst he))
      (wrap_inside (n:=n) (t:=t) (by omega) hx.2 (congrArg Prod.snd he))
    exact ha ▸ hm
  · intro hh
    apply mem_image_of_mem
    refine mem_sites.mpr ⟨?_,hh⟩
    rw [mem_box] at hx ⊢
    omega

def exceptions (T U : Set Pt) (s : ℕ) : Set Pt :=
  {o | ¬ ∃ V, CopyOf V U ∧ Match T V o s}

theorem periodic_loss {D : Set Pt} (hn : 0<n) (hd : Repeats n D)
    (he : ∀ p ∈ exceptions T U s, ∃ q ∈ D, Grid.dist p q ≤ k) :
    (sites (exceptions T U s) n).card ≤ (diamond 0 k).card * (sites D n).card := by
  let f := fun x => if x ∈ D then (1:ℕ) else 0
  have hh (p) : f (wrap n p) = f p := by simp only [f,hd p]
  calc
    _ = ∑ p ∈ box n, if p ∈ exceptions T U s then (1:ℕ) else 0 := by simp [sites]
    _ ≤ ∑ p ∈ box n, ∑ d ∈ diamond 0 k, f (p+d) := by
      apply sum_le_sum
      intro p _
      split
      next hp =>
        obtain ⟨q,hq,hx⟩ := he p hp
        have ha : q-p ∈ diamond 0 k := by
          rw [mem_diamond]
          simp [Grid.dist] at hx ⊢
          omega
        exact le_trans (by simp [f,hq]) (single_le_sum (f:=fun d => f (p+d))
          (fun _ _ => Nat.zero_le _) ha)
      next => exact Nat.zero_le _
    _ = _ := by
      rw [sum_comm]
      simp only [sum_shift hn f hh,sum_const,smul_eq_mul]
      simp [f,sites]

theorem Discharge.controls {g : Config → Prop} (a : Discharge t r k w g)
    (hc : Covers t r T) (U : Set Pt) (s d : ℕ)
    (he : ∀ V, Covers t r V → ∀ p ∈ exceptions V U s, ∃ q ∈ defects V g, Grid.dist p q ≤ d) :
    density (exceptions T U s) ≤ (diamond 0 d).card * ((w:ℝ)*density T-k) := by
  rw [mul_sub,← mul_assoc,le_sub_iff_add_le]
  apply relative_count (by positivity) (s+t+t)
  intro n hn
  let N := n+s+t
  let V := repeatBox T N t
  have hn' : 0 < N := by unfold N;omega
  have hp : Repeats N V := repeatBox_repeats _ _ _
  have hv : Covers t r V := repeatBox_covers hn' hc
  have hh : sites (exceptions T U s) n ⊆ sites (exceptions V U s) N := by
    intro o ho
    obtain ⟨hb,hm⟩ := mem_sites.mp ho
    apply mem_sites.mpr
    refine ⟨?_,?_⟩
    · rw [mem_box] at hb ⊢
      unfold N;omega
    · rintro ⟨W,hW,hx⟩
      exact hm ⟨W,hW,fun x hd => (repeat_interior (in_larger hb hd)).symm.trans (hx x hd)⟩
  have ha := (card_le_card hh).trans (periodic_loss hn' (repeats_defects _ hp) (he V hv))
  have hb := a.quantitative hn' hp hv
  have hb' : (box n).card ≤ (box N).card := by
    rw [box_card,box_card]
    have : n ≤ N := by unfold N; omega
    gcongr
  have hl := (Nat.add_le_add_right (Nat.mul_le_mul_right k hb') _).trans
    (hb.trans (Nat.mul_le_mul_right w (repeatBox_card T N t)))
  have hl' := Nat.mul_le_mul_left (diamond 0 d).card hl
  have hu : (sites (exceptions T U s) n).card + (diamond 0 d).card*k*(box n).card ≤
      (diamond 0 d).card*w*(sites T (n+(s+t+t))).card := by
    rw [show n+(s+t+t) = N+t by unfold N;omega]
    rw [Nat.mul_add] at hl'
    rw [add_comm,mul_assoc,mul_comm k, mul_assoc,mul_comm w]
    exact (Nat.add_le_add_left ha _).trans hl'
  exact_mod_cast hu

end Broadcast.Grid
end
