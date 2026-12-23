import Broadcast.Stability
/-! Section 13. Count distinct translates and square symmetries on
the infinite grid. A two-row observation suffices for injectivity. -/
namespace Broadcast.Grid.Shapes
open Packed
abbrev ID := Bool × Bool × Fin 17

def read (s : Plane.Motion) (x : Pt) : ℤ := (motion s x).1-4*(motion s x).2
def form (a b : Bool) (x : Pt) : ℤ := read ⟨a,false,b⟩ x
def on (z : ℤ) := z%17=0 ∨ z%17=3 ∨ z%17=10
instance (z : ℤ) : Decidable (on z) := by unfold on;infer_instance
def test (i : ID) (x : Pt) := decide (on (form i.1 i.2.1 x + i.2.2.val))
def model (i : ID) := {x | test i x=true}

variable {i j : ID} {T U : Set Pt}

theorem read_sub (s : Plane.Motion) (x y : Pt) : read s (x-y) = read s x-read s y := by
  simp only [read,motion_sub,Prod.fst_sub,Prod.snd_sub]
  ring

theorem model_copy (i : ID) : CopyOf (model i) model17 := by
  obtain ⟨a,b,k⟩ := i
  let s : Plane.Motion := ⟨a,false,b⟩
  refine ⟨motion s.inv (-(k.val:ℤ),0),s.inv,?_⟩
  ext x
  rw [in_move,Plane.Motion.inv_inv,motion_sub,turn_forward]
  simp [model,test,on,form,read,model17,cyclic,res,s,sub_add_eq_add_sub]

theorem sign_rule (s : Plane.Motion) :
    ∃ (b : Bool) (e : ℤ), ∀ x, on (read s x) ↔ on (form s.swap b x+e) := by
  rcases s with ⟨a,_|_,b⟩
  · exact ⟨b,0,fun x => by simp [form]⟩
  refine ⟨!b,3,fun x => ?_⟩
  have he : read ⟨a,true,b⟩ x = -form a (!b) x := by
    cases a <;> cases b <;> simp [read,form,motion,intFlip] <;> ring
  change on (read ⟨a,true,b⟩ x) ↔ on (form a (!b) x+3)
  rw [he]
  generalize form a (!b) x=z
  rw [show z+3=3-(-z) by ring]
  simp only [on,Int.sub_emod 3 (-z) 17]
  have hh := Int.emod_nonneg (-z) (by decide : (17:ℤ)≠0)
  have hu := Int.emod_lt_of_pos (-z) (by decide : (0:ℤ)<17)
  generalize (-z)%17=u at *
  interval_cases u <;> decide

theorem copy_iff : CopyOf T model17 ↔ ∃ i, T=model i := by
  constructor
  · rintro ⟨p,s,rfl⟩
    obtain ⟨b,e,he⟩ := sign_rule s.inv
    let v := e-form s.inv.swap b p
    let k : Fin 17 := ⟨(v%17).toNat,by omega⟩
    refine ⟨⟨s.inv.swap,b,k⟩,?_⟩
    ext x
    have h₀ : motion s.inv (x-p)∈model17 ↔ on (read s.inv (x-p)) := by
      simp [model17,cyclic,res,read,on]
    rw [in_move,h₀,he]
    have hw : form s.inv.swap b (x-p) = form s.inv.swap b x - form s.inv.swap b p :=
      read_sub _ _ _
    rw [hw]
    change _ ↔ test (s.inv.swap,b,k) x=true
    rw [test,decide_eq_true_iff]
    have hz (c : ℤ) : (c-form s.inv.swap b p+e)%17=(c+k.val)%17 := by
      rw [show c-form s.inv.swap b p+e=c+v by unfold v;ring]
      simp only [k,Int.toNat_of_nonneg (Int.emod_nonneg v (by decide : (17:ℤ)≠0)),
        Int.add_emod_emod]
    simp only [on,hz]
  · rintro ⟨i,rfl⟩; exact model_copy i

def tags : List ID := [false,true].flatMap fun a =>
  [false,true].flatMap fun b => (List.finRange 17).map fun k => (a,b,k)
def rows : List Pt := [0,1].flatMap fun y => (List.range 17).map fun x => ((x:ℤ),y)
def signature (xs : List Pt) (i : ID) := xs.map (test i)

theorem all_tags (i : ID) : i∈tags := by
  obtain ⟨_|_,_|_,k⟩ := i <;> simp [tags]

set_option maxHeartbeats 2500000 in
theorem unique_rows : (tags.map (signature rows)).Nodup := by decide +kernel

theorem injective : Function.Injective model := by
  intro i j he
  apply List.inj_on_of_nodup_map unique_rows (all_tags i) (all_tags j)
  apply List.map_congr_left
  intro x _
  exact Bool.eq_iff_iff.mpr (show x∈model i ↔ x∈model j by rw [he])


def centered := tags.filter fun i => test i 0
def offsets : List Pt := ((List.range 9).flatMap fun x =>
  (List.range 9).map fun y => ((x:ℤ)-4,(y:ℤ)-4)).filter fun p => decide (Grid.dist 0 p≤4)

theorem center_test (i : ID) : i∈centered ↔ 0∈model i := by
  rw [centered,List.mem_filter,and_iff_right (all_tags i)]
  rfl

set_option maxHeartbeats 2500000 in
theorem unique_stars : (centered.map (signature offsets)).Nodup ∧ centered.length=12 := by
  decide +kernel

theorem the_models :
    {T : Set Pt | Minimizer 3 3 T}.ncard=68 ∧
    {T : Set Pt | Minimizer 3 3 T ∧ 0∈T}.ncard=12 := by
  classical
  have he : {T : Set Pt | Minimizer 3 3 T}=Set.range model := by
    ext T
    simp only [Set.mem_ofPred_eq,classify33,copy_iff,Set.mem_range,eq_comm]
  have ht : {T : Set Pt | Minimizer 3 3 T ∧ 0∈T}=
      model '' (centered.toFinset : Set ID) := by
    ext T
    simp only [Set.mem_ofPred_eq,classify33,copy_iff,Set.mem_image,Finset.mem_coe,
      List.mem_toFinset,center_test]
    constructor
    · rintro ⟨⟨i,rfl⟩,h⟩
      exact ⟨i,h,rfl⟩
    · rintro ⟨i,h,rfl⟩
      exact ⟨⟨i,rfl⟩,h⟩
  rw [he,Set.ncard_range_of_injective injective,ht,Set.ncard_image_of_injective _ injective,
    Set.ncard_coe_finset,List.toFinset_card_of_nodup (List.Nodup.of_map _ unique_stars.1),unique_stars.2]
  simp [Nat.card_eq_fintype_card,ID]

theorem star_identifies (ht : Minimizer 3 3 T) (hu : Minimizer 3 3 U)
    (hx : 0∈T) (hy : 0∈U) (he : Match T U 0 4) : T=U := by
  obtain ⟨i,rfl⟩ := copy_iff.mp ((classify33 _).mp ht)
  obtain ⟨j,rfl⟩ := copy_iff.mp ((classify33 _).mp hu)
  refine congrArg model (List.inj_on_of_nodup_map unique_stars.1
    ((center_test _).mpr hx) ((center_test _).mpr hy) ?_)
  apply List.map_congr_left
  intro x h
  have hh := of_decide_eq_true (List.mem_filter.mp h).2
  exact Bool.eq_iff_iff.mpr (he x hh)

end Broadcast.Grid.Shapes
