import Broadcast.Rich

/-! §§10–11. An unextended edge supplies two distinct rich endpoints
in its strict quadrant. A common quadrant cannot be charged twice. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Shell.Spec
open Grid
variable (a : Spec) {T : Set Pt} {p : Pt} {e : Dir} {b : Bool} {x y : ℤ}

def donors (T : Set Pt) (p : Pt) := (diamond p (a.D+1)).filter (a.Rich T)
def part (T : Set Pt) (p : Pt) (c : Bool × Bool) :=
  (a.donors T p).filter (fun q => zone p q = c)

theorem endpoints {u v i j : ℤ} (hu : 0 < u) (hv : 0 < v) (hi : 0 < i) (hj : 0 < j)
    (hq : loc p e b u v ∈ T) (hz : loc p e b i j ∈ T)
    (h₁ : u+v ≤ (a.D:ℤ)+1) (h₂ : i+j ≤ (a.D:ℤ)+1)
    (hd : 0 < (u-i).natAbs+(v-j).natAbs) (ht : (u-i).natAbs+(v-j).natAbs < a.t)
    (hb : balanced (u,v) (i,j)) :
    2 ≤ (a.part T p (quad e b)).card := by
  have hn : loc p e b u v ≠ loc p e b i j := by rw [Ne,← zero_iff,loc_dist]; omega
  have hh : Grid.dist (loc p e b u v) (loc p e b i j) < a.t := by rwa [loc_dist]
  have he := a.rich_of_pair hq hz hn ((symm _ _).trans_lt hh) (balanced_loc.mpr hb)
  have he' := a.rich_of_pair hz hq (Ne.symm hn) hh (balanced_symm (balanced_loc.mpr hb))
  apply one_lt_card.mpr
  exact ⟨_,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_diamond.mpr (by rw [loc_norm]; omega),he⟩,
    zone_loc hu hv _ _ _⟩,_,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_diamond.mpr (by rw [loc_norm]; omega),he'⟩,zone_loc hi hj _ _ _⟩,hn⟩

theorem break_pair (hp : p ∈ T) (hc : Covers a.t a.r T)
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hk : x+y = a.k+1)
    (h : a.Quiet T p (loc p e b (x-1) y)) (h' : a.Quiet T p (loc p e b x y))
    (hn : ¬ a.Reach T p e b x y) : 2 ≤ (a.part T p (quad e b)).card := by
  have hC := a.forced hp hc hx hy hk h hn
  obtain ⟨i,j,h₁,h₂,h₃,hU,hV⟩ := a.two_suppliers hp hc (by omega) hy hk h' hn
  have hr := a.range
  have hd : a.D = 2*a.k+a.r-2 := rfl
  have ht : a.t = a.k+a.r-1 := rfl
  by_cases ha : 2*i+1 < a.t
  · apply a.endpoints _ _ _ _ hC hU <;> try dsimp [balanced]
    all_goals omega
  · apply a.endpoints _ _ _ _ hU hV <;> try dsimp [balanced]
    all_goals omega

def Broken (T : Set Pt) (p : Pt) (e : Dir) (b : Bool) :=
  ¬ a.Reach T p e b a.k 1

theorem axis_break (hp : a.Low T p) (hc : Covers a.t a.r T)
    (hs : 3 ≤ a.k ∨ a.OnlyA T p) (hd : ¬ a.Hit T p e) (hn : a.Broken T p e b) :
    2 ≤ (a.part T p (quad e b)).card ∧ ¬ a.Broken T p (perp e b) e.2 := by
  have := a.k_ge
  have h := a.clear hp hs hd b (x := (a.k:ℤ)-1) (y := 1) (by omega)
  have h' := a.clear hp hs hd b (x := a.k) (y := 1) (by omega)
  refine ⟨a.break_pair hp.1 hc (by omega) (by omega) rfl h h' hn,?_⟩
  have hC := a.forced hp.1 hc (by omega : (2:ℤ) ≤ a.k) (by decide : (1:ℤ) ≤ 1) rfl h hn
  intro hb
  apply hb
  have := a.range
  have hd' : a.D = 2*a.k+a.r-2 := rfl
  exact ⟨(a.D:ℤ)+1-a.k,(a.k:ℤ)-1,by omega,by omega,by omega,by rwa [loc_swap]⟩

theorem quad_unique {d : Dir} {c : Bool} (he : quad e b = quad d c) :
    d = e ∨ (d = perp e b ∧ c = e.2) := by
  rcases d with ⟨i,u⟩
  rcases e with ⟨j,v⟩
  cases i <;> cases j <;> simp [quad,perp] at he ⊢ <;> simp_all

end Broadcast.Shell.Spec
end
