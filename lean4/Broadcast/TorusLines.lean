import Broadcast.OriginalModels
/-! The four modular level sets on a half-open square.
Give a bijection from n consecutive parameters to *all* points
of each level set, including for composite and even moduli. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Text
variable {n t : ℕ} {T : Set Z}

def residue (n : ℕ) (p : Z) : Z := (p.1%(n:ℤ),p.2%(n:ℤ))

theorem mod_iff {x y : ℤ} : x % (n:ℤ) = y % (n:ℤ) ↔ (n:ℤ) ∣ x-y := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.dvd_iff_emod_eq_zero]

theorem residue_eq (n : ℕ) (p q : Z) :
    residue n p = residue n q ↔ (n:ℤ) ∣ p.1-q.1 ∧ (n:ℤ) ∣ p.2-q.2 := by
  simp only [residue,Prod.mk.injEq,mod_iff]

theorem inside (hn : 0<n) (p : Z) : residue n p ∈ Board.ground n n := by
  have hn' : (0:ℤ)<n := by omega
  exact Board.mem_ground.mpr
    ⟨⟨Int.emod_nonneg _ hn'.ne',Int.emod_lt_of_pos _ hn'⟩,
     ⟨Int.emod_nonneg _ hn'.ne',Int.emod_lt_of_pos _ hn'⟩⟩

theorem residue_fixed {p : Z} (hp : p∈Board.ground n n) : residue n p=p := by
  rw [Board.mem_ground] at hp
  exact Prod.ext (Int.emod_eq_of_lt hp.1.1 hp.1.2) (Int.emod_eq_of_lt hp.2.1 hp.2.2)

theorem bit_residue (hp : Grid.AxisPeriods n T) (p : Z) :
    Grid.bit T p = Grid.bit T (residue n p) := by
  have he : residue n p + n • ((p.1/n,p.2/n):Z) = p := by
    ext <;> simp [residue,Int.emod_add_mul_ediv]
  exact Grid.bit_eq.mpr (by simpa only [he] using hp.all ((p.1/n,p.2/n):Z) (residue n p))

structure Direction (d : Z) (f g : Z → ℤ) : Prop where
  fixed : ∀ (p : Z) (i : ℕ), f (p+i • d) = f p
  varies : ∀ (p : Z) (i : ℕ), g (p+i • d) = g p + i
  invert : ∀ (n : ℕ) (p q : Z), ((n:ℤ)∣f p-f q ∧ (n:ℤ)∣g p-g q) ↔
    ((n:ℤ)∣p.1-q.1 ∧ (n:ℤ)∣p.2-q.2)

theorem dx : Direction (0,1) (fun p => p.1) (fun p => p.2) :=
  ⟨by simp,by simp,fun _ _ _ => Iff.rfl⟩
theorem dy : Direction (1,0) (fun p => p.2) (fun p => p.1) :=
  ⟨by simp,by simp,fun _ _ _ => and_comm⟩
theorem dplus : Direction (1,-1) (fun p => p.1+p.2) (fun p => p.1) := by
  refine ⟨by intros; simp; ring,by simp,?_⟩
  intro n p q
  rw [show p.1+p.2-(q.1+q.2) = (p.1-q.1)+(p.2-q.2) by ring]
  constructor
  · rintro ⟨h,hx⟩
    exact ⟨hx,(dvd_add_right hx).mp h⟩
  · exact fun ⟨h₁,h₂⟩ => ⟨dvd_add h₁ h₂,h₁⟩
theorem dminus : Direction (1,1) (fun p => p.1-p.2) (fun p => p.1) := by
  refine ⟨by simp,by simp,?_⟩
  intro n p q
  rw [show p.1-p.2-(q.1-q.2) = (p.1-q.1)-(p.2-q.2) by ring]
  constructor
  · rintro ⟨h,hx⟩
    exact ⟨hx,by simpa using dvd_sub hx h⟩
  · exact fun ⟨h₁,h₂⟩ => ⟨dvd_sub h₁ h₂,h₁⟩

theorem param_count {f g : Z → ℤ} {d : Z} (D : Direction d f g)
    (hn : 0<n) (hp : Grid.AxisPeriods n T) (p : Z) :
    ∑ i∈range n, Grid.bit T (p+i • d) = lines n T f (f p) := by
  let s := (Board.ground n n).filter fun q => (n:ℤ) ∣ f q - f p
  have key (x y : Z) : residue n x=residue n y ↔
      (n:ℤ)∣f x-f y ∧ (n:ℤ)∣g x-g y := (residue_eq n x y).trans (D.invert n x y).symm
  have count : lines n T f (f p) = ∑ q∈s, Grid.bit T q := by
    have he : {q ∈ board n n | q∈T ∧ (n:ℤ)∣f q-f p} = ↑(s.filter fun q => q∈T) := by
      ext q
      simp only [board_eq,Set.mem_ofPred_eq,mem_coe,mem_filter,s]
      tauto
    rw [lines,he,Set.ncard_coe_finset,card_filter]
    rfl
  rw [count]
  apply sum_bij (fun i _ => residue n (p+i • d))
  · intro i _
    refine mem_filter.mpr ⟨inside hn _,?_⟩
    have he := ((key _ (p+i • d)).mp (residue_fixed (inside hn _))).1
    rwa [D.fixed] at he
  · intro i hi j hj he
    have hh := ((key _ _).mp he).2
    rw [D.varies,D.varies,add_sub_add_left_eq_sub,←mod_iff] at hh
    rw [mem_range] at hi hj
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at hh
    omega
  · intro q hq
    obtain ⟨hu,hf⟩ := mem_filter.mp hq
    have hn' : (0:ℤ)<n := by omega
    let x := (g q-g p)%(n:ℤ)
    have hx : 0≤x := Int.emod_nonneg _ hn'.ne'
    have hl : x<(n:ℤ) := Int.emod_lt_of_pos _ hn'
    refine ⟨x.toNat,mem_range.mpr (by omega),?_⟩
    apply Eq.trans _ (residue_fixed hu)
    symm
    rw [key,D.fixed,D.varies,Int.toNat_of_nonneg hx,←sub_sub]
    exact ⟨hf,Int.dvd_self_sub_emod⟩
  · intro i _; exact bit_residue hp _

theorem torus_iff (hn : 0<n) :
    torus n T ↔ Grid.AxisPeriods n T ∧ Grid.FourLines n T := by
  have ha : (∀ p : Z, (p.1+n,p.2) ∈ T ↔ p ∈ T) ∧
      (∀ p : Z, (p.1,p.2+n) ∈ T ↔ p ∈ T) ↔ Grid.AxisPeriods n T := by
    simp only [Grid.AxisPeriods,Grid.IsPeriod,Prod.forall,Prod.mk_add_mk,add_zero]
  unfold torus
  rw [←and_assoc,ha]
  apply and_congr_right
  intro hp
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    intro d hd p
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact (param_count dy hn hp p).trans (h _).2.1
    · exact (param_count dx hn hp p).trans (h _).1
    · exact (param_count dplus hn hp p).trans (h _).2.2.1
    · exact (param_count dminus hn hp p).trans (h _).2.2.2
  · rintro ⟨k,h⟩
    refine ⟨k,fun c => ⟨?_,?_,?_,?_⟩⟩
    · exact (param_count dx hn hp (c,0)).symm.trans (h _ (by decide) _)
    · exact (param_count dy hn hp (0,c)).symm.trans (h _ (by decide) _)
    · simpa using (param_count dplus hn hp (c,0)).symm.trans (h _ (by decide) _)
    · simpa using (param_count dminus hn hp (c,0)).symm.trans (h _ (by decide) _)

/-- Level sets are taken literally, with a common cardinality for
x, y, x+y and x-y. No periodicity hypothesis on the input. -/
theorem D (ht : 3≤t) (T : Set Z) :
    (∃ c : ℝ, ∀ p, total t T p=c) ↔ torus (2*t) T := by
  rw [torus_iff (by omega),←Grid.exact_D_common ht]
  constructor
  · rintro ⟨c,h⟩
    refine ⟨Grid.rawSignal t T 0,fun p => ?_⟩
    exact Nat.cast_inj (R:=ℝ) |>.mp
      (by rw [←(total_formula _ _ _).2,←(total_formula _ _ 0).2,h,h])
  · rintro ⟨k,h⟩
    exact ⟨k,fun p => by rw [(total_formula _ _ _).2,h]⟩

end Broadcast.Text
end
