import Broadcast.Cubes

/-! Relabeling bits of a finite stencil. The two elementary
relabellings used for prices are involutions. Larger symmetries
are checked by composing the elementary steps. -/
namespace Broadcast.Packed

def move (m : ℕ) : Wiring → ℕ
  | [] => 0
  | (i,j)::L => bif m.testBit j then 2^i ||| move m L else move m L

def Rel (w : Wiring) (m n : ℕ) := ∀ i j, (i,j) ∈ w → n.testBit i = m.testBit j
def Full (w : Wiring) (univ : ℕ) :=
  (w.map Prod.fst).Nodup ∧ word (w.map Prod.fst) = univ
def Mirror (w : Wiring) := w.all (fun p => w.contains p.swap) = true

instance (w : Wiring) (u : ℕ) : Decidable (Full w u) := by unfold Full; infer_instance
instance (w : Wiring) : Decidable (Mirror w) := by unfold Mirror; infer_instance

theorem move_sub (m : ℕ) (w : Wiring) : move m w ≼ₘ word (w.map Prod.fst) := by
  induction w with
  | nil => exact zero_sub _
  | cons a w ih =>
    obtain ⟨i,j⟩ := a
    rw [move,List.map_cons,word]
    have ht := ih.trans (join_right (2^i) _)
    cases m.testBit j
    · exact ht
    · exact below_join (join_left _ _) ht

theorem move_rel (m : ℕ) {w : Wiring} (h : (w.map Prod.fst).Nodup) : Rel w m (move m w) := by
  induction w with
  | nil => simp [Rel]
  | cons a w ih =>
    obtain ⟨i,j⟩ := a
    rw [List.map_cons,List.nodup_cons] at h
    intro x y hxy
    rw [move]
    rcases List.mem_cons.mp hxy with he|ht
    · cases he
      have hh := mt (move_sub m w i) (mt (test_word _ _).mp h.1)
      cases m.testBit j <;> simp [Bool.eq_false_iff.mpr hh]
    · have hn : i ≠ x := fun he => h.1 (by subst x; exact List.mem_map.mpr ⟨(i,y),ht,rfl⟩)
      cases m.testBit j <;> simp [hn,ih h.2 x y ht]

theorem Full.sub {w u} (h : Full w u) (m : ℕ) : move m w ≼ₘ u :=
  h.2 ▸ move_sub m w

theorem Full.hit {w u} (h : Full w u) {i} (hi : Nat.testBit u i = true) :
    ∃ j, (i,j) ∈ w := by
  rw [← h.2,test_word,List.mem_map] at hi
  obtain ⟨⟨i',j⟩,ht,rfl⟩ := hi
  exact ⟨j,ht⟩

theorem Rel.eq {w u m n n'} (h : Rel w m n) (h' : Rel w m n') (hw : Full w u)
    (hn : n ≼ₘ u) (hn' : n' ≼ₘ u) : n = n' := by
  rw [← hw.2] at hn hn'
  apply ext_word hn hn'
  intro i hi
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := List.mem_map.mp hi
  exact (h x y hxy).trans (h' x y hxy).symm

theorem Rel.move_eq {w u m n} (h : Rel w m n) (hw : Full w u) (hn : n ≼ₘ u) :
    move m w = n :=
  Rel.eq (move_rel _ hw.1) h hw (hw.sub _) hn

theorem Rel.back {w m n} (h : Rel w m n) (hs : Mirror w) : Rel w n m := by
  intro i j hi
  exact (h j i (List.contains_iff_mem.mp (List.all_eq_true.mp hs _ hi))).symm

theorem Rel.meet {w m n a b} (h : Rel w m n) (h' : Rel w a b) :
    Rel w (m &&& a) (n &&& b) := by
  intro i j hi
  simp [h i j hi,h' i j hi]

theorem Rel.rank {w m n} (h : Rel w m n) :
    penalty n (w.map Prod.fst) = penalty m (w.map Prod.snd) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i,j⟩ := a
    have hh := h i j (List.mem_cons_self ..)
    specialize ih fun _ _ hm => h _ _ (List.mem_cons_of_mem _ hm)
    simp only [List.map_cons,penalty,List.length_map,hh,ih]

def composite (a b c : Wiring) :=
  c.all fun p => b.any fun q => q.1 == p.1 && a.contains (q.2,p.2)

theorem Rel.comp {a b c : Wiring} {m n l} (h : Rel a m n) (h' : Rel b n l)
    (hc : composite a b c = true) : Rel c m l := by
  intro i j hij
  have hp := List.all_eq_true.mp hc (i,j) hij
  simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at hp
  obtain ⟨⟨k,l⟩,hk,rfl,hl⟩ := hp
  exact (h' k l hk).trans (h l j hl)

end Broadcast.Packed
