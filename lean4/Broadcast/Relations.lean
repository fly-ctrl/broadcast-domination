import Broadcast.Fixed
/-! Projection of the finite constraint system to relations on
actual neighboring towers, including the center. -/
namespace Broadcast.Packed
open Grid

def Respects (D : List ℕ) (R : List Bond) (F : ℕ → Pt → ℕ → Bool) :=
  D.all fun m => allIDs.all fun i =>
    !m.testBit i || (if i=504 then F m 0 m else R.any fun e =>
      e.key == m && e.id == i && e.targets.all (F m (coord i)))

variable {M k : ℕ} {T : Set Pt} {p q : Pt} {R : List Bond} {D : List ℕ}

theorem respects {F : ℕ → Pt → ℕ → Bool} (hm : Radius M k)
    (hc : Respects D R F=true)
    (hp : photo M T p ∈ D) (ht : Tracks M T p R)
    (hq : q ∈ T) (hd : Grid.dist p q ≤ k) :
    F (photo M T p) (q-p) (photo M T q) = true := by
  obtain ⟨i,hi,rfl⟩ := hm.locate hd
  have ha : i ∈ allIDs := (test_word _ _).mp (by rw [big_ids]; exact hm.bounded i hi)
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc _ hp) i ha
  rw [(photo_bit hm.bounded hi).mpr hq,Bool.not_true,Bool.false_or] at h
  split at h
  next he =>
    subst i
    simpa only [show coord 504=0 by decide +kernel,add_zero,sub_self] using h
  next =>
    obtain ⟨e,he,hx⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,beq_iff_eq] at hx
    have hy := (ht _ he hx.1.1.symm).2
    rw [hx.1.2] at hy
    rw [add_sub_cancel_left]
    exact List.all_eq_true.mp hx.2 _ hy

def Separated (A B : List ℕ) (R : List Bond) :=
  Respects A R (fun _ _ n => !(B.contains n))

theorem separated {A B : List ℕ} (hm : Radius M k)
    (hc : Separated A B R=true)
    (hp : photo M T p ∈ A) (ht : Tracks M T p R)
    (hq : q ∈ T) (hn : photo M T q ∈ B) : k < Grid.dist p q := by
  by_contra! hd
  have hh := respects hm hc hp ht hq hd
  simp [hn] at hh

/-- Some first hop (or the origin) forces the desired second
displacement, subject to all tower keys lying in D. -/
def requires (M : ℕ) (R : List Bond) (D : List ℕ) (m : ℕ) (u : Pt) :=
  R.any fun b => b.key == m &&
    let j := index (u-coord b.id)
    M.testBit j && coord j == u-coord b.id &&
    b.targets.all (fun n => !(D.contains n) || n.testBit j)

theorem require_tower {u : Pt} (hm : M ≼ₘ big) (ha : ∀ p ∈ T, photo M T p ∈ D)
    (ht : Tracks M T p R) (hc : requires M R D (photo M T p) u = true) :
    p+u ∈ T := by
  obtain ⟨b,hb,hx⟩ := List.any_eq_true.mp hc
  dsimp only at hx
  simp only [Bool.and_eq_true,beq_iff_eq] at hx
  obtain ⟨he,⟨hi,hj⟩,hy⟩ := hx
  have hh := ht _ hb he.symm
  have hv := List.all_eq_true.mp hy _ hh.2
  simp only [List.contains_iff_mem.mpr (ha _ hh.1),Bool.not_true,Bool.false_or] at hv
  have hw := (photo_bit hm hi).mp hv
  rwa [hj,add_assoc,add_sub_cancel] at hw

def Forces (R : List Bond) (m : ℕ) (u : Pt) :=
  R.any fun b => b.key == m && b.targets.all fun n => R.any fun e =>
    e.key == n && coord b.id + coord e.id == u && e.targets.all (· == m)

theorem forced_copy {u : Pt} (ht : ∀ p ∈ T, Tracks M T p R) (hp : p ∈ T)
    (hc : Forces R (photo M T p) u=true) :
    p+u ∈ T ∧ photo M T (p+u) = photo M T p := by
  obtain ⟨b,hb,hx⟩ := List.any_eq_true.mp hc
  rw [Bool.and_eq_true,beq_iff_eq] at hx
  have hh := ht p hp b hb hx.1.symm
  obtain ⟨e,he,hv⟩ := List.any_eq_true.mp (List.all_eq_true.mp hx.2 _ hh.2)
  simp only [Bool.and_eq_true,beq_iff_eq] at hv
  have hw := ht _ hh.1 e he hv.1.1.symm
  rw [← hv.1.2,← add_assoc]
  exact ⟨hw.1,beq_iff_eq.mp (List.all_eq_true.mp hv.2 _ hw.2)⟩

end Broadcast.Packed
