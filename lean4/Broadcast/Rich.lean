import Broadcast.Extend
import Broadcast.Examples

/-! §11. A 13-point substitute for the longer pair table. Only
balanced offsets occur in a break. We check the lower bounds needed
for charging, with strict slack after the allowed charges. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Shell
open Grid

def balanced (p q : Pt) := (p.1-q.1).natAbs ≤ (p.2-q.2).natAbs + 1 ∧
  (p.2-q.2).natAbs ≤ (p.1-q.1).natAbs + 1

theorem balanced_symm {p q : Pt} (h : balanced p q) : balanced q p := by
  unfold balanced at *
  omega

theorem balanced_loc {p : Pt} {e : Dir} {b : Bool} {x y u v : ℤ} :
    balanced (loc p e b x y) (loc p e b u v) ↔ balanced (x,y) (u,v) := by
  unfold balanced loc sg
  split_ifs <;> dsimp <;> omega

theorem balance_dir {p : Pt} {e : Dir} {b : Bool} {u v : ℕ}
    (h : balanced p (loc p e b u v)) : u ≤ v+1 := by
  have hb := (balanced_loc (p := p) (e := e) (b := b) (x := 0) (y := 0)
    (u := u) (v := v)).mp (by simpa using h)
  dsimp [balanced] at hb
  omega

def mini (r t d : ℕ) :=
  ∑ z ∈ near2, pair r (capped t r z 0) (capped t r z (↑((d+1)/2),↑(d/2)))

theorem mini3 (d : ℕ) (hd : d ≤ 4) : 21 ≤ mini 3 5 d := by
  interval_cases d <;> decide +kernel

theorem mini4 (d : ℕ) (hd : d ≤ 3) : 17 ≤ mini 4 5 d := by
  interval_cases d <;> decide +kernel

theorem mini44 : 16 ≤ mini 4 5 4 := by decide +kernel

theorem mini46 (d : ℕ) (hd : d ≤ 5) : 17 ≤ mini 4 6 d := by
  interval_cases d <;> decide +kernel

namespace Spec
variable (a : Spec)

def Rich (T : Set Pt) (p : Pt) := p ∈ T ∧
  ((a.r = 3 ∧ 21 ≤ a.credit T p) ∨ (a.r = 4 ∧
    (17 ≤ a.credit T p ∨ (a.k = 2 ∧ 16 ≤ a.credit T p ∧ ∃ q ∈ T, Grid.dist q p = 4))))

theorem rich_credit {T : Set Pt} {p : Pt} (h : a.Rich T p) : 16 ≤ a.credit T p := by
  rcases h.2 with ⟨_,h⟩|⟨_,h|⟨_,h,_⟩⟩ <;> omega

theorem cap_shrink {s t r : ℕ} {u v u' v' : ℕ} (hu : u' ≤ u) (hv : v' ≤ v)
    (hd : s+(u-u')+(v-v') ≤ t) (z : Pt) :
    capped s r z (↑u',↑v') ≤ capped t r z (↑u,↑v) := by
  dsimp [capped,power,Grid.dist]
  omega

theorem mini_income {T : Set Pt} {p : Pt} {e : Dir} {b : Bool} {u v : ℕ}
    (h : Towards T p e b u v) (hbal : u ≤ v+1) (hd : u+v < a.t)
    {s : ℕ} (hs : 1 ≤ s) (hl : s ≤ a.t) :
    mini a.r s (min (u+v) (s-1)) ≤ a.credit T p := by
  let f : Pt → Pt := fun z => loc p e b z.1 z.2
  have hi : Function.Injective f := fun _ _ h => Prod.ext (loc_inj.mp h).1 (loc_inj.mp h).2
  apply le_trans _ (a.subset_credit T p (near2.image f))
  rw [sum_image hi.injOn,mini]
  apply sum_le_sum
  intro z _
  apply le_trans _ (a.payment_pair h.hp h.hq h.hn (f z))
  apply pair_mono a.demands
  · unfold val capped power f
    rw [loc_norm]
    simp only [Grid.dist,Prod.fst_zero,Prod.snd_zero,sub_zero]
    omega
  · have ho := h.ho
    change capped _ _ _ _ ≤ capped _ _ (loc p e b z.1 z.2) _
    have he : capped a.t a.r (loc p e b z.1 z.2) (loc p e b u v) =
        capped a.t a.r z (u,v) := by rw [capped,power,loc_dist]; rfl
    rw [he]
    exact cap_shrink (by omega) (by omega) (by omega) _

theorem rich_of_pair {T : Set Pt} {p q : Pt} (hp : p ∈ T) (hq : q ∈ T)
    (hn : p ≠ q) (hd : Grid.dist q p < a.t) (hb : balanced p q) : a.Rich T p := by
  obtain ⟨e,b,u,v,hv,rfl⟩ := normalize p q
  have hh := balance_dir hb
  rw [loc_norm] at hd
  have hi (s : ℕ) := a.mini_income (s := s) (show Towards T p e b u v from ⟨hp,hq,hn,hv⟩) hh (by omega)
  have h₅ := hi 5 (by decide : 1 ≤ 5) a.t_ge
  have ht : a.t = a.k+a.r-1 := rfl
  refine ⟨hp,?_⟩
  rcases a.range with ⟨hr,hk⟩|⟨hr,hk⟩
  · rw [hr] at h₅
    exact Or.inl ⟨hr,(mini3 _ (by omega)).trans h₅⟩
  · refine Or.inr ⟨hr,?_⟩
    by_cases hk' : a.k = 2
    · rw [hr] at h₅
      by_cases hle : u+v ≤ 3
      · exact Or.inl ((mini4 _ (by omega)).trans h₅)
      · rw [show min (u+v) (5-1) = 4 by omega] at h₅
        exact Or.inr ⟨hk',mini44.trans h₅,_,hq,by rw [loc_norm]; omega⟩
    · have h₆ := hi 6 (by decide : 1 ≤ 6) (by omega)
      rw [hr] at h₆
      exact Or.inl ((mini46 _ (by omega)).trans h₆)

end Spec
end Broadcast.Shell
end
