import Broadcast.Crossing
/-! Detect a common orientation. At strength 3 the two possible
families have four keys in common; do not orient such a key locally. -/
namespace Broadcast
open Grid Packed

namespace Four4

def chains : Bool → List ℕ
  | true => [key3,key4,key8,key9]
  | false => [key1,key2,key6,key7]

theorem split_keys : finalKeys.all (fun m => fixedKeys.contains m ||
    (chains true).contains m || (chains false).contains m)=true := by decide +kernel
theorem directions : Separated (chains true) (chains false) laws=true := by decide +kernel

theorem orient {T : Set Pt} (h : Minimizer 4 4 T) (hn : ¬CopyOf T model10) :
    ∃ b, ∀ p ∈ T, photo big T p ∈ chains b := by
  have ht := local_rules h
  have hh (p) (hp : p ∈ T) : photo big T p ∈ chains true ∨ photo big T p ∈ chains false := by
    have hx := List.all_eq_true.mp split_keys _ (ht p hp).1
    have he : photo big T p ∉ fixedKeys := fun hx => hn (rigid h hp hx)
    simpa only [Bool.or_eq_true,List.contains_iff_mem,he,false_or] using hx
  by_cases he : ∃ p ∈ T, photo big T p ∈ chains true
  · refine ⟨true,connected (P:=fun p => photo big T p ∈ chains true)
      (fun p hp => walkable hp (ht p hp)) he ?_⟩
    intro p hp ha q hq hd
    exact (hh q hq).resolve_right fun hb =>
      (separated big_ball directions ha (ht _ hp).2 hq hb).not_ge hd
  · push Not at he
    exact ⟨false,fun p hp => (hh p hp).resolve_left (he p hp)⟩

end Four4

namespace D34

def lowerPair : Bool → List ℕ
  | true => [key0,key1,key4,key5]
  | false => [key5,key7,key17,key19]

def upperPair : Bool → List ℕ
  | true => [key14,key15,key18,key19]
  | false => [key0,key2,key12,key14]

def axial (b : Bool) := lowerPair b ++ upperPair b
def exclusive : Bool → List ℕ
  | true => [key1,key4,key15,key18]
  | false => [key2,key7,key12,key17]

def elevation (b : Bool) (m : ℕ) : ℤ := if (lowerPair b).contains m then -1 else 1

set_option maxHeartbeats 3500000
set_option maxRecDepth 4000

theorem split_keys (b : Bool) : finalKeys.all (fun m => fixedKeys.contains m ||
    (axial b).contains m || (exclusive (!b)).contains m)=true := by cases b <;> decide +kernel

theorem directions : Separated (exclusive true) (exclusive false) laws=true :=
  by decide +kernel

theorem repeat_steps (b : Bool) : BothSteps (exclusive b) laws b=true :=
  by cases b <;> decide +kernel

theorem orient {T : Set Pt} (h : Minimizer 3 4 T) (hn : ¬CopyOf T model6) :
    ∃ b, ∀ p ∈ T, photo medium T p ∈ axial b := by
  have ht := local_rules h
  have hh := opposite_lines (T:=T) (fun p hp => (ht p hp).2)
    (repeat_steps true) (repeat_steps false) directions
  have hv : ∃ b, ∀ p ∈ T, photo medium T p ∉ exclusive (!b) := by
    rcases hh with he|he
    · exact ⟨false,he⟩
    · exact ⟨true,he⟩
  obtain ⟨b,hb⟩ := hv
  refine ⟨b,?_⟩
  intro p hp
  have hx := List.all_eq_true.mp (split_keys b) _ (ht _ hp).1
  have he : photo medium T p ∉ fixedKeys := fun hx => hn (rigid h hp hx)
  simpa only [Bool.or_eq_true,List.contains_iff_mem,he,hb p hp,false_or,or_false] using hx

end D34
end Broadcast
