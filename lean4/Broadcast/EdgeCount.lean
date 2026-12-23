import Broadcast.EdgeFlows
/-! Convert the integer tariff to the boundary correction in §15. -/
noncomputable section
namespace Broadcast.Board.EdgeCost
open Grid Finset

def ends (m i : ℕ) : ℕ := (if i=0 then 1 else 0)+(if i=m-1 then 1 else 0)
theorem count_ends {m : ℕ} (hm : 8 ≤ m) :
    (∑ i ∈ range m, ends m i)=2 := by
  simp only [ends,sum_add_distrib]
  rw [sum_ite_eq',sum_ite_eq',if_pos (mem_range.mpr (by omega)),
    if_pos (mem_range.mpr (by omega))]

theorem sign_end {m : ℕ} (hm : 8 ≤ m) (i : ℕ) :
    sign i (m-1-(i:ℤ))=0 ∧ ends m i=0 ∨
    sign i (m-1-(i:ℤ))=1 ∧ ends m i=1 ∨
    sign i (m-1-(i:ℤ))= -1 ∧ ends m i=1 := by
  simp only [sign,ends]; split_ifs <;> omega

def tariff (m n i j : ℕ) : ℕ :=
  9884160 + 4447872*ends m i + 4447872*ends n j + 1976832*ends m i*ends n j

theorem tariff_le {m n : ℕ} (hm : 8 ≤ m) (hn : 8 ≤ n) (i j : ℕ) :
    tariff m n i j ≤ ask (tag (frame m n (i,j))) * scale (tag (frame m n (i,j))) := by
  simp only [tariff,tag,frame]
  rcases sign_end hm i with ⟨hi,hi'⟩|⟨hi,hi'⟩|⟨hi,hi'⟩ <;>
    rcases sign_end hn j with ⟨hj,hj'⟩|⟨hj,hj'⟩|⟨hj,hj'⟩ <;>
    rw [hi,hi',hj,hj'] <;> decide

theorem total_tariff {m n : ℕ} (hm : 8 ≤ m) (hn : 8 ≤ n) :
    (∑ i ∈ range m, ∑ j ∈ range n, tariff m n i j) =
      (30*m*n+27*m+27*n+24)*329472 := by
  have he (i : ℕ) : ∑ j ∈ range n, tariff m n i j =
      (9884160 + 4447872*ends m i)*n + 4447872*2 + 1976832*ends m i*2 := by
    unfold tariff
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul,
      ← mul_sum,← mul_sum,count_ends hn]
    ring
  simp only [he,sum_add_distrib,← sum_mul,← mul_sum,sum_const,card_range,smul_eq_mul,count_ends hm]
  ring

theorem tower_bound (hall : ∀ d, Regular d → Priced d) {m n : ℕ}
    {S : Finset Pt} (hm : 8 ≤ m) (hn : 8 ≤ n) (h : Cover m n S) :
    30*m*n+27*m+27*n+24 ≤ S.card*170 := by
  have hh := dual_rectangle hall hm hn h
  rw [ground_sum] at hh
  have hu := (sum_le_sum (s:=range m) (fun i _ =>
    sum_le_sum (s:=range n) (fun j _ => tariff_le hm hn i j))).trans hh
  rw [total_tariff hm hn,show budget=56010240 by rfl] at hu
  omega

end Broadcast.Board.EdgeCost
