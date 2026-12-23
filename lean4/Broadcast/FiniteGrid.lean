import Broadcast.Short
/-! §15. Bridge the zero-origin rectangle in ℤ² to the actual
finite board in the square certificate, retaining multiplicities. -/
open Finset
noncomputable section
namespace Broadcast.Board
open Grid

def ground (m n : ℕ) : Finset Pt := Ico (0:ℤ) m ×ˢ Ico (0:ℤ) n

def Cover (m n : ℕ) (S : Finset Pt) : Prop :=
  S ⊆ ground m n ∧ ∀ p ∈ ground m n, 3 ≤ ∑ q ∈ S, power 3 p q

variable {m n : ℕ} {p : Pt} {S : Finset Pt}

@[simp] theorem mem_ground : p ∈ ground m n ↔
    (0 ≤ p.1 ∧ p.1 < m) ∧ (0 ≤ p.2 ∧ p.2 < n) := by
  simp [ground]

theorem ground_sum {α : Type*} [AddCommMonoid α] (m n : ℕ) (f : Pt → α) :
    ∑ p ∈ ground m n, f p = ∑ i ∈ range m, ∑ j ∈ range n, f (i,j) := by
  rw [← sum_product (range m) (range n) (fun p => f (p.1,p.2))]
  apply sum_bij' (fun (p : Pt) _ => (p.1.toNat,p.2.toNat)) (fun (p : ℕ × ℕ) _ => ((p.1:ℤ),(p.2:ℤ)))
  · intro p hp; simp at hp ⊢;omega
  · intro p hp; simp at hp ⊢;omega
  · intro p hp; simp at hp; ext <;> simp <;> omega
  · intro p _;simp
  · intro p hp; simp at hp; simp [Int.toNat_of_nonneg hp.1.1,Int.toNat_of_nonneg hp.2.1]

theorem size_ground (m n : ℕ) : (ground m n).card=m*n := by
  simp [ground,Int.card_Ico]

def pt (a : Site m n) : Pt := (a.1.val,a.2.val)
theorem pt_injective : Function.Injective (pt (m:=m) (n:=n)) := by
  intro a b h;simpa [pt,Prod.ext_iff,Fin.ext_iff] using h

theorem pt_inside (a : Site m n) : pt a ∈ ground m n := by
  simp [pt]

def fin (hp : p ∈ ground m n) : Site m n :=
  (⟨p.1.toNat,by rw [mem_ground] at hp;omega⟩,⟨p.2.toNat,by rw [mem_ground] at hp;omega⟩)
theorem fin_pt (hp : p ∈ ground m n) : pt (fin hp) = p := by
  rw [mem_ground] at hp
  simp [pt,fin,Int.toNat_of_nonneg hp.1.1,Int.toNat_of_nonneg hp.2.1]

theorem one_pt (a b : Site m n) : one 3 a b = power 3 (pt a) (pt b) := by
  simp [one,pt,gap,power,Grid.dist]
  omega

theorem to_board (h : Cover m n S) :
    ∃ s : List (Site m n), Valid 3 3 s ∧ s.length = S.card := by
  let g := fun p : {p // p ∈ S} => fin (h.1 p.property)
  have he (p : {p // p ∈ S}) : pt (g p) = p.val := fin_pt _
  have hi : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    rw [← he,← he,hab]
  refine ⟨S.attach.toList.map g,⟨(nodup_toList _).map hi,?_⟩,by simp⟩
  intro x y
  have hh := h.2 _ (pt_inside (x,y))
  rw [← sum_attach] at hh
  refine hh.trans_eq ?_
  rw [received,List.map_map]
  have hm : one 3 (x,y) ∘ g = fun p => power 3 (pt (x,y)) p.val := by
    funext p;rw [Function.comp_apply,one_pt,he]
  rw [hm,← List.sum_toFinset _ (nodup_toList _),toList_toFinset]

theorem of_board {s : List (Site m n)} (h : Valid 3 3 s) :
    ∃ S, Cover m n S ∧ S.card = s.length := by
  refine ⟨(s.map pt).toFinset,⟨?_,?_⟩,by rw [List.toFinset_card_of_nodup (h.1.map pt_injective),
    List.length_map]⟩
  · intro p hp
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact pt_inside _
  · intro p hp
    refine (h.2 (fin hp).1 (fin hp).2).trans_eq ?_
    rw [List.sum_toFinset _ (h.1.map pt_injective),List.map_map,received]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro q _
    change one 3 (fin hp) q=power 3 p (pt q)
    rw [one_pt,fin_pt]

theorem gamma_le (h : Cover m n S) : gamma 3 3 m n ≤ S.card :=
  Nat.sInf_le (show S.card ∈ {k | ∃ s : List (Site m n), Valid 3 3 s ∧ s.length=k} from
    to_board h)

theorem realized (m n : ℕ) : ∃ S, Cover m n S ∧ S.card=gamma 3 3 m n := by
  have hh : Cover m n (ground m n) := by
    refine ⟨Subset.rfl,?_⟩
    intro p hp
    simpa [power,Grid.dist] using (single_le_sum (f:=power 3 p) (fun _ _ => Nat.zero_le _) hp)
  obtain ⟨s,hs,he⟩ := Nat.sInf_mem (s:={k | ∃ s : List (Site m n), Valid 3 3 s ∧ s.length=k})
    ⟨_,to_board hh⟩
  obtain ⟨S,hS,hc⟩ := of_board hs
  exact ⟨S,hS,hc.trans he⟩

end Broadcast.Board
end
