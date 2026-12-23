import Broadcast.Compass

/-! §9. Payments along geodesics. At each radius we can use one
point (also beyond the endpoint) or as many shortest-path sites as
are guaranteed by the transverse coordinate. -/
open Finset
noncomputable section
namespace Broadcast.Shell
open Grid
namespace Spec
variable (a : Spec)

def shell (p : Pt) (j : ℕ) := (diamond p j).filter (fun x => Grid.dist x p = j)
def income (T : Set Pt) (p : Pt) (j : ℕ) := ∑ x ∈ shell p j, a.payment T x p

@[simp] theorem mem_shell {p x : Pt} {j : ℕ} : x ∈ shell p j ↔ Grid.dist x p = j := by
  simp only [shell,mem_filter,mem_diamond]
  omega

theorem via_shells (s : Finset ℕ) (T : Set Pt) (p : Pt) :
    ∑ j ∈ s, a.income T p j ≤ a.credit T p := by
  have hd : (s : Set ℕ).PairwiseDisjoint (shell p) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj => hij ((mem_shell.mp hi).symm.trans (mem_shell.mp hj))
  rw [show (∑ j ∈ s, a.income T p j) = ∑ x ∈ s.biUnion (shell p), a.payment T x p by
    rw [sum_biUnion hd]; rfl]
  exact a.subset_credit T p _

def path (p : Pt) (e : Dir) (b : Bool) (j w : ℕ) := loc p e b ((j:ℤ)-w) w

theorem path_mem {j w : ℕ} (hw : w ≤ j) (p : Pt) (e : Dir) (b : Bool) :
    path p e b j w ∈ shell p j := by
  rw [mem_shell,path,loc_norm]
  omega

theorem path_inj (p : Pt) (e : Dir) (b : Bool) (j : ℕ) :
    Function.Injective (path p e b j) := by
  intro x y h
  rw [path,path,loc_inj] at h
  omega

def tariff (j l : ℕ) := pair a.r (min a.r (a.t-j)) (min a.r (a.t-l))

structure Towards (T : Set Pt) (p : Pt) (e : Dir) (b : Bool) (u v : ℕ) : Prop where
  hp : p ∈ T
  hq : loc p e b u v ∈ T
  hn : p ≠ loc p e b u v
  ho : v ≤ u

theorem path_one {T : Set Pt} {p : Pt} {e : Dir} {b : Bool} {u v : ℕ}
    (h : Towards T p e b u v) {j l : ℕ} (hjl : j ≤ u+v+l) (hlj : u+v ≤ j+l) :
    a.tariff j l ≤ a.income T p j := by
  have hx := path_mem (min_le_right v j) p e b
  apply le_trans _ (single_le_sum (f := fun x => a.payment T x p) (by intros; omega) hx)
  apply a.payment_at h.hp h.hq h.hn (mem_shell.mp hx).le
  rw [path,loc_dist]
  omega

theorem path_many {T : Set Pt} {p : Pt} {e : Dir} {b : Bool} {u v j l m : ℕ}
    (h : Towards T p e b u v) (hv : m ≤ v) (hj : m ≤ j) (hd : j+m ≤ u+v) (hl : u+v ≤ j+l) :
    (m+1) * a.tariff j l ≤ a.income T p j := by
  let f := fun i => path p e b j (j-u+i)
  have h₁ := h.ho
  have hi : Function.Injective f := fun i i' h => Nat.add_left_cancel (path_inj p e b j h)
  have hs : (Finset.range (m+1)).image f ⊆ shell p j := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    exact path_mem (by omega : j-u+i ≤ j) _ _ _
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun x => a.payment T x p) hs (by intros; omega))
  rw [sum_image hi.injOn]
  have he : (m+1) * a.tariff j l = ∑ _i ∈ Finset.range (m+1), a.tariff j l := by simp
  rw [he]
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  have hx := path_mem (by omega : j-u+i ≤ j) p e b
  apply a.payment_at h.hp h.hq h.hn (mem_shell.mp hx).le
  unfold path
  rw [loc_dist]
  omega

end Spec
end Broadcast.Shell
end
