import Broadcast.Adjacent
/-! Small explicit lists of necessary neighbor choices.
No converse about local-to-global realizability is used. -/
namespace Broadcast.Packed
open Grid

structure Bond where
  key : ℕ
  id : ℕ
  targets : List ℕ

def Tracks (M : ℕ) (T : Set Pt) (p : Pt) (R : List Bond) :=
  ∀ e ∈ R, photo M T p=e.key →
    p+coord e.id ∈ T ∧ photo M T (p+coord e.id) ∈ e.targets

def Bond.guard (L : List ℕ) (e : Bond) (d : Overlap) :=
  e.id == d.id && e.key.testBit e.id &&
    L.all (fun n => d.near e.key != d.far n || e.targets.contains n)

def Bonds (M : ℕ) (L : List ℕ) (D : List Overlap) (R : List Bond) :=
  D.all (Overlap.check M) && R.all (fun e => D.any (e.guard L))

variable {M : ℕ} {T : Set Pt} {p : Pt} {R : List Bond} {L : List ℕ}

theorem follow {D : List Overlap} (hm : M ≼ₘ big) (h : Bonds M L D R=true)
    (hu : ∀ i, M.testBit i=true → p+coord i ∈ T → photo M T (p+coord i) ∈ L) :
    Tracks M T p R := by
  rw [Bonds,Bool.and_eq_true] at h
  intro e he hx
  obtain ⟨d,hd,ha⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.2 _ he)
  have hh := List.all_eq_true.mp h.1 _ hd
  have hi := (Overlap.property hh).1
  simp only [Bond.guard,Bool.and_eq_true,beq_iff_eq] at ha
  rw [ha.1.1]
  have hk : p+coord d.id ∈ T :=
    (photo_bit hm hi).mp (by rw [hx,← ha.1.1]; exact ha.1.2)
  have ht := List.all_eq_true.mp ha.2 _ (hu d.id hi hk)
  rw [← d.visible hh T p,hx,bne_self_eq_false,Bool.false_or,List.contains_iff_mem] at ht
  exact ⟨hk,ht⟩

theorem read_of_hit {D : Dict} (h : D.every (fun m => L.contains m)=true)
    {n : ℕ} (hm : Hit D n) : n ∈ L := List.contains_iff_mem.mp (hm.enforce h)

theorem observed {x y i j : ℕ} (hm : M ≼ₘ big)
    (hi : M.testBit i=true) (hj : M.testBit j=true)
    (he : coord x + coord i = coord y + coord j) (T : Set Pt) (p : Pt) :
    (photo M T (p+coord x)).testBit i = (photo M T (p+coord y)).testBit j := by
  apply Bool.eq_iff_iff.mpr
  rw [photo_bit hm hi,photo_bit hm hj,add_assoc,add_assoc,he]

def mismatch (M x y n : ℕ) : List ℕ → List (ℕ × ℕ) → Bool
  | [],[] => true
  | m::ms, (i,j)::ds =>
    M.testBit i && M.testBit j && coord x + coord i == coord y + coord j &&
    n.testBit i != m.testBit j && mismatch M x y n ms ds
  | _,_ => false

theorem exclude {x y n : ℕ} {ds : List (ℕ × ℕ)} (hm : M ≼ₘ big)
    (ha : mismatch M x y n L ds = true) (hn : photo M T (p+coord x) = n)
    (hl : photo M T (p+coord y) ∈ L) : False := by
  induction L generalizing ds with
  | nil => simp at hl
  | cons m l ih =>
    cases ds with
    | nil => cases ha
    | cons d ds =>
      obtain ⟨i,j⟩ := d
      simp only [mismatch,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ha
      obtain ⟨⟨⟨⟨hi,hj⟩,he⟩,hneq⟩,ht⟩ := ha
      rcases List.mem_cons.mp hl with hv|hv
      · have hh := observed hm hi hj he T p
        rw [hn,hv] at hh
        exact hneq hh
      · exact ih ht hv

structure Clash where
  n : ℕ
  other : ℕ
  pairs : List (ℕ × ℕ)

def Clash.check (M : ℕ) (R : List Bond) (e : Bond) (n : ℕ) (h : Clash) :=
  n == h.n && R.any (fun b => b.key == e.key && b.id == h.other &&
    mismatch M e.id b.id n b.targets h.pairs)

def refineRule (M : ℕ) (R : List Bond) (z : Bond × List Clash) :=
  let e := z.1
  R.any fun b => b.key == e.key && b.id == e.id &&
    b.targets.all fun n => e.targets.contains n || z.2.any (Clash.check M R e n)

theorem strengthen {Z : List (Bond × List Clash)} (hm : M ≼ₘ big) (h : Tracks M T p R)
    (hv : Z.all (refineRule M R)=true) : Tracks M T p (Z.map Prod.fst) := by
  intro e he hh
  obtain ⟨⟨e,c⟩,hz,rfl⟩ := List.mem_map.mp he
  obtain ⟨b,hb,hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp hv _ hz)
  simp only [Bool.and_eq_true,beq_iff_eq] at hc
  have hx := h _ hb (hh.trans hc.1.1.symm)
  rw [hc.1.2] at hx
  refine ⟨hx.1,?_⟩
  have ht := List.all_eq_true.mp hc.2 _ hx.2
  rw [Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true] at ht
  rcases ht with ho|⟨z,_,ho⟩
  · exact ho
  obtain ⟨_,hg⟩ := Bool.and_eq_true _ _ |>.mp ho
  obtain ⟨b,hb,hg⟩ := List.any_eq_true.mp hg
  simp only [Bool.and_eq_true,beq_iff_eq] at hg
  exact (exclude hm hg.2 rfl (h _ hb (hh.trans hg.1.1.symm)).2).elim

theorem contains_possible {J : List ℕ} (hh : photo M T p ∈ L) (h : Tracks M T p R)
    (hc : L.all (fun m => J.contains m || R.any (fun b => b.key == m && b.targets.isEmpty))=true) :
    photo M T p ∈ J := by
  have ht := List.all_eq_true.mp hc _ hh
  rw [Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true] at ht
  rcases ht with hj|⟨b,hb,hv⟩
  · exact hj
  rw [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at hv
  have := (h b hb hv.1.symm).2
  simp [hv.2] at this

end Broadcast.Packed
