import Broadcast.Grid

/-! §§12,14,16,19. Any union of congruence classes with a common slope.
The two counting inequalities lose at most one period on the boundary. -/
open Finset Filter
namespace Broadcast.Grid

def res (l : ℕ) (a : ℤ) (p : Pt) := (p.1 - a * p.2) % (l:ℤ)

def cyclic (l : ℕ) (a : ℤ) (R : Finset ℤ) : Set Pt :=
  {p | res l a p ∈ R}

private def pack (l : ℕ) (a : ℤ) (pi : Pt × ℤ) : Pt × ℤ :=
  ((pi.1.1 + pi.2, pi.1.2), res l a pi.1)

private def unpack (l : ℕ) (a : ℤ) (pj : Pt × ℤ) : Pt × ℤ :=
  let i := (pj.1.1 - a * pj.1.2 - pj.2) % (l : ℤ)
  ((pj.1.1 - i, pj.1.2), i)

private theorem unpack_pack {l : ℕ} {a : ℤ} {p : Pt} {i : ℤ}
    (h : 0 ≤ i ∧ i < l) : unpack l a (pack l a (p,i)) = (p,i) := by
  dsimp [unpack, pack, res]
  rw [Int.sub_emod_emod, show p.1 + i - a * p.2 - (p.1 - a * p.2) = i by ring,
    Int.emod_eq_of_lt h.1 h.2, add_sub_cancel_right]

private theorem pack_unpack {l : ℕ} {a : ℤ} {p : Pt} {j : ℤ}
    (h : 0 ≤ j ∧ j < l) : pack l a (unpack l a (p,j)) = (p,j) := by
  dsimp [unpack, pack, res]
  rw [sub_add_cancel, sub_right_comm, Int.sub_emod_emod, sub_sub_cancel,
    Int.emod_eq_of_lt h.1 h.2]

theorem cyclic_density {l : ℕ} (hl : 0 < l) (a : ℤ) {R : Finset ℤ}
    (hR : ∀ j ∈ R, 0 ≤ j ∧ j < l) :
    density (cyclic l a R) = (R.card : ℝ)/l := by
  have hpos : (0:ℤ) < l := by omega
  let J := Ico (0:ℤ) (l:ℤ)
  have hJ : J.card = l := by simp [J, Int.card_Ico]
  apply le_antisymm
  · apply density_le l
    intro n
    have h : ((sites (cyclic l a R) n) ×ˢ J).card ≤ ((box (n+l)) ×ˢ R).card := by
      apply card_le_card_of_injOn (pack l a)
      · rintro ⟨p,i⟩ hi
        obtain ⟨hp,hi⟩ := mem_product.mp hi
        obtain ⟨hp,hr⟩ := mem_sites.mp hp
        have := mem_Ico.mp hi
        exact mem_product.mpr ⟨in_larger hp (by dsimp [pack, dist]; omega), hr⟩
      · rintro ⟨p,i⟩ hi ⟨q,j⟩ hj h
        have he := congrArg (unpack l a) h
        rwa [unpack_pack (mem_Ico.mp (mem_product.mp hi).2),
          unpack_pack (mem_Ico.mp (mem_product.mp hj).2)] at he
    rw [card_product, card_product, hJ, mul_comm _ R.card] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact_mod_cast h
  · apply le_density l
    intro n
    have h : ((box n) ×ˢ R).card ≤ (sites (cyclic l a R) (n+l) ×ˢ J).card := by
      apply card_le_card_of_surjOn (pack l a)
      rintro ⟨p,j⟩ hj
      obtain ⟨hp,hj⟩ := mem_product.mp hj
      have he := pack_unpack (a := a) (p := p) (hR j hj)
      refine ⟨unpack l a (p,j), ?_, he⟩
      have hi : (unpack l a (p,j)).2 ∈ J :=
        mem_Ico.mpr ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
      refine mem_product.mpr ⟨mem_sites.mpr ⟨in_larger hp ?_, ?_⟩, hi⟩
      · have := mem_Ico.mp hi
        dsimp [dist, unpack] at this ⊢
        omega
      · change (pack l a (unpack l a (p,j))).2 ∈ R
        rwa [he]
    rw [card_product, card_product, hJ, mul_comm _ R.card] at h
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact_mod_cast h

/-- Any finite list of *distinct offsets* giving enough signal on all phases
suffices, even if some nonzero contributions have been omitted. -/
theorem cyclic_covers {l : ℕ} (hl : 0 < l) (a : ℤ) (R : Finset ℤ) (t r : ℕ)
    (s : Finset Pt)
    (h : ∀ i : Fin l, r ≤ ∑ q ∈ s,
      if (((i.val:ℤ) + (q.1 - a*q.2)) % (l:ℤ)) ∈ R then power t 0 q else 0) :
    Covers t r (cyclic l a R) := by
  intro p
  have hp : 0 ≤ res l a p := Int.emod_nonneg _ (by omega)
  have hp' : res l a p < l := Int.emod_lt_of_pos _ (by omega)
  let i : Fin l := ⟨(res l a p).toNat, by omega⟩
  let good := fun q : Pt => (((i.val:ℤ) + (q.1 - a*q.2)) % (l:ℤ)) ∈ R
  refine ⟨(s.filter good).image (p + ·), ?_, ?_⟩
  · intro w hw
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
    have hq' := (mem_filter.mp hq).2
    change res l a (p + q) ∈ R
    have hi : (i.val:ℤ) = res l a p := by dsimp [i]; omega
    dsimp [good] at hq'
    rw [hi, res, Int.emod_add_emod] at hq'
    dsimp [res]
    rwa [show p.1 + q.1 - a*(p.2+q.2) = p.1 - a*p.2 + (q.1 - a*q.2) by ring]
  · rw [sum_image (fun _ _ _ _ h' => add_left_cancel h'), sum_filter]
    refine (h i).trans_eq (sum_congr rfl ?_)
    intro q _
    simp [power, dist]

end Broadcast.Grid
