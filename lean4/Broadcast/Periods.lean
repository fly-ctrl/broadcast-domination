import Broadcast.Period

/-! §2. Independent integer translation periods imply equal axis
periods. Double counting gives the exact upper density as the fraction
of occupied cells, with no least-period assumption. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid

def det (u v : Pt) := u.1*v.2-u.2*v.1
def IsPeriod (T : Set Pt) (u : Pt) := ∀ p, p+u ∈ T ↔ p ∈ T
def DoublyPeriodic (T : Set Pt) := ∃ u v, det u v ≠ 0 ∧ IsPeriod T u ∧ IsPeriod T v

variable {T : Set Pt} {u v : Pt} {n : ℕ}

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

theorem axis_repeats (hx : IsPeriod T (2*(n:ℤ),0)) (hy : IsPeriod T (0,2*(n:ℤ))) :
    Repeats n T := by
  intro p
  let f (z : ℤ) := (z+n)/(2*(n:ℤ))
  have he (z : ℤ) : wrap1 n z + f z * (2*n) = z := by
    rw [mul_comm]
    unfold wrap1 f
    have := Int.emod_add_mul_ediv (z+n) (2*(n:ℤ))
    omega
  have hh : wrap n p + (f p.1 • (2*(n:ℤ), (0:ℤ)) + f p.2 • ((0:ℤ),2*(n:ℤ))) = p := by
    ext <;> simp [wrap,he]
  have hp := ((hx.mult (f p.1)).add (hy.mult (f p.2))) (wrap n p)
  rwa [hh,iff_comm] at hp

theorem DoublyPeriodic.square (h : DoublyPeriodic T) : ∃ n, 0 < n ∧ Repeats n T := by
  obtain ⟨u,v,hd,hu,hv⟩ := h
  refine ⟨(det u v).natAbs, Int.natAbs_pos.mpr hd,axis_repeats ?_ ?_⟩
  · have he : v.2 • u + (-u.2) • v = (det u v,(0:ℤ)) := by
      ext <;> simp [zsmul_eq_mul,det] <;> ring
    have hx := (hu.mult v.2).add (hv.mult (-u.2))
    rw [he] at hx
    rw [Int.natCast_natAbs,abs_eq_max_neg]
    cases le_total (det u v) (-(det u v)) with
    | inl hl => rw [max_eq_right hl]; simpa [two_mul] using hx.neg.add hx.neg
    | inr hl => rw [max_eq_left hl]; simpa [two_mul] using hx.add hx
  · have he : (-v.1) • u + u.1 • v = ((0:ℤ),det u v) := by
      ext <;> simp [zsmul_eq_mul,det] <;> ring
    have hy := (hu.mult (-v.1)).add (hv.mult u.1)
    rw [he] at hy
    rw [Int.natCast_natAbs,abs_eq_max_neg]
    cases le_total (det u v) (-(det u v)) with
    | inl hl => rw [max_eq_right hl]; simpa [two_mul] using hy.neg.add hy.neg
    | inr hl => rw [max_eq_left hl]; simpa [two_mul] using hy.add hy

def visits (T : Set Pt) (d : Pt) (n : ℕ) := ∑ x ∈ box n, if x+d ∈ T then (1:ℕ) else 0

theorem visits_card (T : Set Pt) (d : Pt) (n : ℕ) :
    visits T d n = ((box n).filter fun p => p+d ∈ T).card := by
  rw [visits,← sum_filter,sum_const,smul_eq_mul,mul_one]

theorem visits_zero (T : Set Pt) (n : ℕ) : visits T 0 n = (sites T n).card := by
  simp [visits_card,sites]

theorem visits_move (T : Set Pt) (u : Pt) {v : Pt} {k : ℕ} (hv : v ∈ box k) (n : ℕ) :
    visits T (u+v) n ≤ visits T u (n+k) ∧ visits T u n ≤ visits T (u+v) (n+k) := by
  rw [visits_card,visits_card,visits_card,visits_card]
  rw [mem_box] at hv
  constructor
  · apply card_le_card_of_injOn (· + v)
    · intro p hp
      rw [SetLike.mem_coe,mem_filter,mem_box] at hp ⊢
      exact ⟨by dsimp; omega,by rw [add_right_comm,add_assoc]; exact hp.2⟩
    · exact fun _ _ _ _ h => add_right_cancel h
  · apply card_le_card_of_injOn (· - v)
    · intro p hp
      rw [SetLike.mem_coe,mem_filter,mem_box] at hp ⊢
      exact ⟨by dsimp; omega,by rw [show p-v+(u+v) = p+u by abel]; exact hp.2⟩
    · exact fun _ _ _ _ h => sub_left_inj.mp h

theorem sum_visits (hn : 0 < n) (ht : Repeats n T) (m : ℕ) :
    ∑ d ∈ box n, visits T d m = (box m).card * (sites T n).card := by
  unfold visits
  rw [sum_comm]
  apply sum_const_nat
  intro p _
  simp_rw [add_comm p]
  rw [sum_shift hn (fun q => if q ∈ T then (1:ℕ) else 0) (by intro q; simp [ht q]) p]
  simpa [visits] using visits_zero T n

theorem density_period (hn : 0 < n) (ht : Repeats n T) :
    density T = ((sites T n).card:ℝ) / (box n).card := by
  have hpos : (0:ℝ) < (box n).card := by rw [box_card]; positivity
  apply le_antisymm
  · apply density_le n
    intro m
    have hh := sum_le_sum (s := box n) fun d hd => (visits_move T 0 hd m).2
    simp only [visits_zero,zero_add,sum_const,smul_eq_mul,sum_visits hn ht] at hh
    rw [div_mul_eq_mul_div,le_div_iff₀ hpos,mul_comm,mul_comm ((sites T n).card : ℝ)]
    exact_mod_cast hh
  · apply le_density n
    intro m
    have hh := sum_le_sum (s := box n) fun d hd => (visits_move T 0 hd m).1
    simp only [visits_zero,zero_add,sum_const,smul_eq_mul,sum_visits hn ht] at hh
    rw [div_mul_eq_mul_div,div_le_iff₀ hpos,mul_comm,mul_comm ((sites T (m+n)).card : ℝ)]
    exact_mod_cast hh

end Broadcast.Grid
end
