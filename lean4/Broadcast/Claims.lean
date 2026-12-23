import Broadcast.Rotated

/-! In a finite directed forest of forward edges, positive claims cost
at most the sum of the vertex weights minus r. Save r on the final
edge by charging all earlier edges to their own tails. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast

def claim (r u v : ℝ) := max (u+v-r) 0

theorem claims {α : Type*} (s : Finset α) (u : α → ℝ) (next : α → α)
    (key : α → ℝ) (inc : ∀ x ∈ s, key x < key (next x))
    {r : ℝ} (hl : ∀ x, 0 ≤ u x) (hu : ∀ x, u x ≤ r)
    (hs : r ≤ ∑ x ∈ s, u x) (hnext : ∀ x ∈ s, 0 < u (next x) → next x ∈ s) :
    r + ∑ x ∈ s, claim r (u x) (u (next x)) ≤ ∑ x ∈ s, u x := by
  let c := fun x => claim r (u x) (u (next x))
  have hm (x) : c x ≤ u x := max_le (by linarith [hu (next x)]) (hl x)
  have hn (x) : 0 ≤ u x - c x := sub_nonneg.mpr (hm x)
  change r + ∑ x ∈ s, c x ≤ _
  rw [← le_sub_iff_add_le,← sum_sub_distrib]
  let P := s.filter (fun x => 0 < c x)
  by_cases h : P.Nonempty
  · obtain ⟨x,hx,hmax⟩ := exists_max_image P key h
    obtain ⟨hx,hc⟩ := mem_filter.mp hx
    have he := inc x hx
    have h₀ : next x ∈ s := hnext x hx (by
      by_contra! hu'
      exact hc.not_ge (max_le (by linarith [hu x]) le_rfl))
    have h₁ : c (next x) ≤ 0 := le_of_not_gt fun hg => he.not_ge
      (hmax _ (mem_filter.mpr ⟨h₀,hg⟩))
    have hd : x ≠ next x := fun hh => he.ne (congrArg key hh)
    have ht : c x = u x + u (next x) - r :=
      max_eq_left (le_of_lt ((lt_max_iff.mp hc).resolve_right (lt_irrefl _)))
    have hsub : ({x,next x} : Finset α) ⊆ s := by intro a ha; simp only [mem_insert,mem_singleton] at ha; rcases ha with rfl|rfl <;> assumption
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hn x))
    rw [sum_insert (by simp [hd]),sum_singleton,ht]
    linarith
  · exact hs.trans (sum_le_sum fun x hx => sub_le_sub_left (show c x ≤ 0 from
      le_of_not_gt fun hg => h ⟨x,mem_filter.mpr ⟨hx,hg⟩⟩) _ |>.trans' (sub_zero _).symm.le)

theorem capped_real {α : Type*} {s : Finset α} {f : α → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ x, 0 ≤ f x) (h : r ≤ ∑ x ∈ s, f x) :
    r ≤ ∑ x ∈ s, min r (f x) := by
  by_cases hu : ∀ x ∈ s, f x ≤ r
  · exact h.trans_eq (sum_congr rfl fun x hx => (min_eq_right (hu x hx)).symm)
  push Not at hu
  obtain ⟨x,hx,h⟩ := hu
  exact (le_min le_rfl h.le).trans
    (single_le_sum (f:=fun y => min r (f y)) (fun y _ => le_min hr (hf y)) hx)

end Broadcast
end
