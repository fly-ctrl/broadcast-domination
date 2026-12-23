import Broadcast.DeepFrame
import Broadcast.FiniteGrid
/-! Match individual payments by translations of their finite
supports. The domain on one side need not be the same as on the other. -/
noncomputable section
namespace Broadcast.Board.EdgeCost
open Grid Branch Finset

def frame (m n : ℕ) (p : Pt) : Frame := ⟨p.1,m-1-p.1,p.2,n-1-p.2⟩
def look (S : Finset Pt) (p : Pt) : Config := view (indicator (S : Set Pt)) p

variable {S : Finset Pt} {m n : ℕ} {p : Pt}

@[simp] theorem look_true : look S p 0=true ↔ p ∈ S := by simp [look,view]

theorem shift_look (S : Finset Pt) (p q : Pt) :
    view (look S p) q=look S (p+q) := view_view _ _ _

theorem shift_frame (m n : ℕ) (p q : Pt) :
    move (frame m n p) q = frame m n (p+q) := by
  simp [frame,move]
  constructor <;> omega

theorem in_frame (m n : ℕ) (p q : Pt) : Inside (frame m n p) q ↔ p+q ∈ ground m n := by
  simp [Inside,frame];omega

theorem regular_frame (hm : 8 ≤ m) (hn : 8 ≤ n) (hp : p ∈ ground m n) :
    Regular (frame m n p) := by
  simp [Regular,Inside,frame] at *
  omega

theorem cover_signal (h : Cover m n S) (hp : p ∈ ground m n) : 3 ≤ sig3 (bits (look S p)) := by
  have hr := h.2 p hp
  have he : ∀ q, power 3 0 (q-p) = power 3 p q := by intro q; simp [power,Grid.dist]
  rw [← local_signal,localSig,← sum_filter]
  have hi : Set.InjOn (· - p) (S : Set Pt) := by intro i _ j _ he; exact sub_left_inj.mp he
  rw [show (∑ q ∈ S, power 3 p q) = ∑ d ∈ S.image (· - p), power 3 0 d by
    rw [sum_image hi]; exact sum_congr rfl (fun q _ => (he q).symm)] at hr
  apply hr.trans
  apply total_le
  intro d hd hpos
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
  exact mem_filter.mpr ⟨near2_complete _ hpos,by simp [look,view,hq]⟩

theorem fits_frame (h : Cover m n S) (p : Pt) :
    FitsBoard (frame m n p) (look S p) := by
  constructor
  · intro q hq
    simp only [look,view,ind_true,mem_coe] at hq
    exact (in_frame _ _ _ _).mpr (h.1 hq)
  · intro q hq
    rw [shift_look]
    exact cover_signal h ((in_frame _ _ _ _).mp hq)

theorem matching {s t : Finset Pt} {f g : Pt → ℕ} (a : Pt)
    (he : ∀ p, f p = g (p+a)) (hf : ∀ p, f p ≠ 0 → p ∈ s)
    (hg : ∀ p, g p ≠ 0 → p ∈ t) :
    ∑ p ∈ s, f p = ∑ p ∈ t, g p := by
  rw [← sum_filter_ne_zero s,← sum_filter_ne_zero t]
  apply sum_bij' (fun p _ => p+a) (fun q _ => q-a)
  · intro p hp
    have h : g (p+a) ≠ 0 := (he p) ▸ (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨hg _ h,h⟩
  · intro p hp
    have h : f (p-a) ≠ 0 := by rw [he,sub_add_cancel];exact (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨hf _ h,h⟩
  · intro p _;simp
  · intro p _;simp
  · intro p _;exact he p

theorem match_each {α : Type*} {s t : Finset Pt} {f g : Pt → α → ℕ} (L : List α)
    (h : ∀ i ∈ L, ∑ p ∈ s, f p i = ∑ p ∈ t, g p i) :
    ∑ p ∈ s, (L.map (f p)).sum = ∑ p ∈ t, (L.map (g p)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib,h a (by simp)]
    rw [ih fun i hi => h i (List.mem_cons_of_mem a hi)]

def receiveAt (m n : ℕ) (S : Finset Pt) (p : Pt) (i : ℕ) :=
  if p ∈ ground m n then quote (tag (frame m n p)) i (look S p) else 0

theorem match_receivers (m n : ℕ) (S : Finset Pt) :
    ∑ p ∈ ground m n, (dirs.map (receiveAt m n S p)).sum =
    ∑ p ∈ S, outlay (frame m n p) (look S p) := by
  unfold outlay
  apply match_each
  intro i hi
  apply matching (pos i)
  · intro p
    simp only [billAt,in_frame,shift_frame,shift_look,add_neg_cancel_right,receiveAt]
  · intro p hp
    by_contra h
    simp [receiveAt,h] at hp
  · intro p hp
    by_contra h
    have hz : bits (view (look S p) (-pos i)) i=false := by simp [bits,look,view,indicator,h]
    simp [billAt,quote,Fee.charge,(fee_spec (tag_ok _) hi).1,hz] at hp

theorem receiver_price (h : Cover m n S) (hp : p ∈ ground m n) :
    ask (tag (frame m n p)) * scale (tag (frame m n p)) ≤ (dirs.map (receiveAt m n S p)).sum := by
  have ha := allowed_frame (fits_frame h p) 0
  rw [shift_frame,add_zero,view_zero] at ha
  have hs := (protected_fee (tag_ok _) (guarded (tag_ok _)) ha (cover_signal h hp)).1
  rw [charge,menu_eq (tag_ok _),List.map_map] at hs
  unfold receiveAt
  simp only [hp,if_true,quote,List.sum_map_mul_right]
  exact Nat.mul_le_mul_right _ hs

end Broadcast.Board.EdgeCost
