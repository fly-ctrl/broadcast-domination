import Broadcast.Requests

/-! §11. A finite packing argument around a donor. A special partner
occupies a noncentral box just like a weak origin. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Shell
open Grid

def U (p : Pt) := p.1+p.2
def V (p : Pt) := p.1-p.2

theorem rotated (p q : Pt) : (Grid.dist p q:ℤ) = max |U p-U q| |V p-V q| := by
  simp only [Grid.dist,U,V,abs_eq_max_neg]
  omega

def rim3 := ((Finset.range 4) ×ˢ (Finset.range 4)).filter
  (fun z => (z.1 = 0 ∨ z.1 = 3) ∨ z.2 = 0 ∨ z.2 = 3)
def rim4 := ((Finset.range 3) ×ˢ (Finset.range 3)).filter
  (fun z => z.1 ≠ 1 ∨ z.2 ≠ 1)

theorem rim3_card : rim3.card = 12 := by decide +kernel
theorem rim4_card : rim4.card = 8 := by decide +kernel

namespace Spec
variable (a : Spec)

def gap := 2*a.k-1 + 2*(a.r-3)

def index (x : ℤ) : ℕ :=
  if a.r = 3 then
    (if x < -((a.k:ℤ)+1) then 0 else if x < 0 then 1 else if x ≤ (a.k:ℤ)+1 then 2 else 3)
  else
    (if 3*x < -((a.D:ℤ)+1) then 0 else if 3*x ≤ (a.D:ℤ)+1 then 1 else 2)

theorem bin {x y : ℤ} (hx : |x| ≤ (a.D:ℤ)+1) (hy : |y| ≤ (a.D:ℤ)+1)
    (he : a.index x = a.index y) :
    |x-y| < a.gap := by
  have := a.range
  have hD : a.D = 2*a.k+a.r-2 := rfl
  rw [abs_le] at hx hy
  rw [abs_lt,gap]
  unfold index at he
  split_ifs at he <;> omega

def rim := if a.r = 3 then rim3 else rim4

theorem in_rim {x y : ℤ} (hl : ((a.gap-(a.r-3):ℕ):ℤ) ≤ max |x| |y|) :
    (a.index x,a.index y) ∈ a.rim := by
  have hr := a.range
  have hD : a.D = 2*a.k+a.r-2 := rfl
  unfold gap at hl
  simp only [abs_eq_max_neg] at hl
  unfold index rim
  split
  · simp only [rim3,mem_filter,mem_product,mem_range]
    split_ifs <;> omega
  · simp only [rim4,mem_filter,mem_product,mem_range]
    split_ifs <;> omega

theorem pack {s : Finset Pt} {p : Pt}
    (hs : ∀ q ∈ s, a.gap-(a.r-3) ≤ Grid.dist q p ∧ Grid.dist q p ≤ a.D+1)
    (hd : ∀ q ∈ s, ∀ z ∈ s, q ≠ z → a.gap ≤ Grid.dist q z) :
    s.card ≤ a.rim.card := by
  let f (q : Pt) := (a.index (U q-U p),a.index (V q-V p))
  have hh (q : Pt) (h : q ∈ s) : |U q-U p| ≤ (a.D:ℤ)+1 ∧ |V q-V p| ≤ (a.D:ℤ)+1 := by
    have := (hs q h).2
    have := rotated q p
    omega
  apply card_le_card_of_injOn f
  · intro q hq
    apply a.in_rim
    rw [← rotated]
    have := (hs q hq).1
    omega
  · intro q hq z hz he
    by_contra hn
    have hu := a.bin (hh q hq).1 (hh z hz).1 (congrArg Prod.fst he)
    have hv := a.bin (hh q hq).2 (hh z hz).2 (congrArg Prod.snd he)
    have := hd q hq z hz hn
    rw [sub_sub_sub_cancel_right] at hu hv
    have := rotated q z
    omega

def clients (T : Set Pt) (p : Pt) :=
  (diamond p (a.D+1)).filter (a.Weak T)

@[simp] theorem mem_clients {q p : Pt} {T : Set Pt} :
    q ∈ a.clients T p ↔ Grid.dist q p ≤ a.D+1 ∧ a.Weak T q := by simp [clients]

theorem rich_ne {T : Set Pt} {p q : Pt} (hp : a.Rich T p) (hq : a.Weak T q) :
    p ≠ q := by
  rintro rfl
  have := a.rich_credit hp
  have := hq.2
  omega

theorem clients_sep {p q z : Pt} {T : Set Pt} (hq : q ∈ a.clients T p)
    (hz : z ∈ T) (hn : z ≠ q) : a.gap ≤ Grid.dist z q :=
  a.weak_separation (a.mem_clients.mp hq).2 hz (Ne.symm hn)

theorem clients_range {p q : Pt} {T : Set Pt} (hp : a.Rich T p) (hq : q ∈ a.clients T p) :
    a.gap ≤ Grid.dist q p ∧ Grid.dist q p ≤ a.D+1 := by
  rw [symm q p]
  exact ⟨a.clients_sep hq hp.1 (a.rich_ne hp (a.mem_clients.mp hq).2),
    (symm _ _).trans_le (a.mem_clients.mp hq).1⟩

theorem clients_pack {p : Pt} {T : Set Pt} (hp : a.Rich T p) :
    (a.clients T p).card ≤ a.rim.card := by
  apply a.pack (p := p)
  · intro q hq
    have := a.clients_range hp hq
    omega
  · intro q hq z hz
    exact a.clients_sep hz (a.mem_clients.mp hq).2.1

theorem special_pack {p : Pt} {T : Set Pt} (hp : a.Rich T p)
    (hr : a.r = 4) (hk : a.k = 2) {z : Pt} (hz : z ∈ T) (hd : Grid.dist z p = 4) :
    (a.clients T p).card < 8 := by
  have hg : a.gap = 5 := by simp [gap,hr,hk]
  have hn : z ∉ a.clients T p := by
    intro hz
    have := a.clients_range hp hz
    omega
  have hh : (insert z (a.clients T p)).card ≤ a.rim.card := by
    apply a.pack (p := p)
    · intro q hq
      rcases mem_insert.mp hq with rfl|h
      · have := a.D_ge; omega
      · have := a.clients_range hp h; omega
    · intro q hq u hu hne
      rcases mem_insert.mp hq with rfl|h
      · exact a.clients_sep ((mem_insert.mp hu).resolve_left (Ne.symm hne)) hz hne
      · rw [symm]
        apply a.clients_sep h _ (Ne.symm hne)
        rcases mem_insert.mp hu with rfl|hu'
        · exact hz
        · exact (a.mem_clients.mp hu').2.1
  rw [card_insert_of_notMem hn,rim,if_neg (by omega),rim4_card] at hh
  omega

theorem rich_strict {p : Pt} {T : Set Pt} (hp : a.Rich T p) :
    8 + (a.clients T p).card < a.credit T p := by
  have h := a.clients_pack hp
  rcases hp.2 with ⟨hr,hv⟩|⟨hr,hv|⟨hk,hv,z,hz,hd⟩⟩
  · rw [rim,if_pos hr,rim3_card] at h; omega
  · rw [rim,if_neg (by omega),rim4_card] at h; omega
  · have := a.special_pack hp hr hk hz hd
    omega

end Spec
end Broadcast.Shell
end
