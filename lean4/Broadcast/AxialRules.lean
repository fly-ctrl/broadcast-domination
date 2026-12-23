import Broadcast.Families
/-! Strength 3 axial stars. After the orientation is known the
neighbor table forces BOTH steps of length six. This replaces a periodic
density saturation argument for lateral spacing. -/
namespace Broadcast.D34
open Grid Packed

def gapRule (b : Bool) (m : ℕ) :=
  requires medium laws (axial b) m (strand b 3 0) &&
  requires medium laws (axial b) m (strand b (-3) 0) &&
  readsAs medium m (strand b 1 0) false && readsAs medium m (strand b 2 0) false

def pairedRule (b : Bool) (m : ℕ) :=
  if elevation b m = -1 then
    (readsAs medium m (strand b 0 2) true || readsAs medium m (strand b 2 2) true) &&
    readsAs medium m (strand b 1 (-1)) true
  else
    readsAs medium m (strand b (-1) 1) true &&
    levelHit medium m b (-2) [0,-2]

set_option maxHeartbeats 4200000
set_option maxRecDepth 4000
theorem axial_gaps (b : Bool) : (axial b).all (gapRule b)=true :=
  by cases b <;> decide +kernel
theorem axial_pairs (b : Bool) : (axial b).all (pairedRule b)=true :=
  by cases b <;> decide +kernel
theorem agrees (b : Bool) : Respects (axial b) laws
    (fun m d n => !((axial b).contains n) ||
      decide ((level b d-elevation b n+elevation b m)%3=0))=true :=
  by cases b <;> decide +kernel

variable {T : Set Pt} {b : Bool}
theorem spacing (h : Minimizer 3 4 T) (ha : ∀ p ∈ T, photo medium T p ∈ axial b) :
    Spacing b T 3 := by
  have ht := local_rules h
  have hh (p) (hp : p ∈ T) := List.all_eq_true.mp (axial_gaps b) _ (ha p hp)
  simp only [gapRule,Bool.and_eq_true] at hh
  refine ⟨by decide,?_,?_⟩
  · intro p hp
    exact ⟨require_tower medium_sub ha (ht _ hp).2 (hh p hp).1.1.1,
      require_tower medium_sub ha (ht _ hp).2 (hh p hp).1.1.2⟩
  · intro p hp i hi hj he
    rcases show i=1 ∨ i=2 by omega with rfl|rfl
    · cases (read_entry medium_sub (hh p hp).1.2).mp he
    · cases (read_entry medium_sub (hh p hp).2).mp he

theorem common (h : Minimizer 3 4 T) (ha : ∀ p ∈ T, photo medium T p ∈ axial b)
    (o : Pt) (ho : o ∈ T) : ∃ k : ℤ, ∀ p ∈ T,
    (level b p-k-elevation b (photo medium T p))%3=0 := by
  have ht := local_rules h
  let k := level b o - elevation b (photo medium T o)
  refine ⟨k,connected (P:=fun p => (level b p-k-elevation b (photo medium T p))%3=0)
    (fun p hp => walkable hp (ht p hp)) ⟨o,ho,by unfold k;omega⟩ ?_⟩
  intro p hp he q hq hd
  have hh := respects medium_ball (agrees b) (ha p hp) (ht _ hp).2 hq hd
  simp only [List.contains_iff_mem.mpr (ha q hq),Bool.not_true,Bool.false_or,
    decide_eq_true_eq,level_sub] at hh
  omega

theorem kind (b : Bool) (m : ℕ) : elevation b m = -1 ∨ elevation b m = 1 := by
  unfold elevation
  split <;> simp

end Broadcast.D34
