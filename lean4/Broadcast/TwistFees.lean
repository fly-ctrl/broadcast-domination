import Broadcast.Reindex
/-! Kernel comparison of the price trees under both generating symmetries. -/
namespace Broadcast.Board.EdgeCost
open Grid Branch
set_option Elab.async false
set_option maxHeartbeats 7500000
private theorem base0_0 : sameFee false 0 0=true := by decide +kernel
private theorem base0_1 : sameFee false 0 1=true := by decide +kernel
private theorem base0_2 : sameFee false 0 2=true := by decide +kernel
private theorem base0_3 : sameFee false 0 3=true := by decide +kernel
private theorem base0_4 : sameFee false 0 4=true := by decide +kernel
private theorem base0_5 : sameFee false 0 5=true := by decide +kernel
private theorem base0_6 : sameFee false 0 6=true := by decide +kernel
private theorem base0_7 : sameFee false 0 7=true := by decide +kernel
private theorem base0_8 : sameFee false 0 8=true := by decide +kernel
private theorem base0_9 : sameFee false 0 9=true := by decide +kernel
private theorem base0_10 : sameFee false 0 10=true := by decide +kernel
private theorem base0_11 : sameFee false 0 11=true := by decide +kernel
private theorem base0_12 : sameFee false 0 12=true := by decide +kernel
private theorem base1_0 : sameFee true 0 0=true := by decide +kernel
private theorem base1_1 : sameFee true 0 1=true := by decide +kernel
private theorem base1_2 : sameFee true 0 2=true := by decide +kernel
private theorem base1_3 : sameFee true 0 3=true := by decide +kernel
private theorem base1_4 : sameFee true 0 4=true := by decide +kernel
private theorem base1_5 : sameFee true 0 5=true := by decide +kernel
private theorem base1_6 : sameFee true 0 6=true := by decide +kernel
private theorem base1_7 : sameFee true 0 7=true := by decide +kernel
private theorem base1_8 : sameFee true 0 8=true := by decide +kernel
private theorem base1_9 : sameFee true 0 9=true := by decide +kernel
private theorem base1_10 : sameFee true 0 10=true := by decide +kernel
private theorem base1_11 : sameFee true 0 11=true := by decide +kernel
private theorem base1_12 : sameFee true 0 12=true := by decide +kernel
private theorem edge0_0 : dirs.all (sameFee false (1,0))=true := by decide +kernel
private theorem edge0_1 : dirs.all (sameFee false (-1,0))=true := by decide +kernel
private theorem edge0_2 : dirs.all (sameFee false (0,1))=true := by decide +kernel
private theorem edge0_3 : dirs.all (sameFee false (0,-1))=true := by decide +kernel
private theorem edge0_4 : dirs.all (sameFee false (1,1))=true := by decide +kernel
private theorem edge0_5 : dirs.all (sameFee false (1,-1))=true := by decide +kernel
private theorem edge0_6 : dirs.all (sameFee false (-1,1))=true := by decide +kernel
private theorem edge0_7 : dirs.all (sameFee false (-1,-1))=true := by decide +kernel
private theorem edge1_0 : dirs.all (sameFee true (1,0))=true := by decide +kernel
private theorem edge1_1 : dirs.all (sameFee true (-1,0))=true := by decide +kernel
private theorem edge1_2 : dirs.all (sameFee true (0,1))=true := by decide +kernel
private theorem edge1_3 : dirs.all (sameFee true (0,-1))=true := by decide +kernel
private theorem edge1_4 : dirs.all (sameFee true (1,1))=true := by decide +kernel
private theorem edge1_5 : dirs.all (sameFee true (1,-1))=true := by decide +kernel
private theorem edge1_6 : dirs.all (sameFee true (-1,1))=true := by decide +kernel
private theorem edge1_7 : dirs.all (sameFee true (-1,-1))=true := by decide +kernel

theorem same_fee {z : Pt} (hz : Tagged z) {i : ℕ} (hi : i ∈ dirs)
    (g : Bool) : sameFee g z i=true := by
  have hh := mem_tags hz
  simp only [tags,border,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [dirs, List.mem_range] at hi
    cases g
    · interval_cases i
      · exact base0_0
      · exact base0_1
      · exact base0_2
      · exact base0_3
      · exact base0_4
      · exact base0_5
      · exact base0_6
      · exact base0_7
      · exact base0_8
      · exact base0_9
      · exact base0_10
      · exact base0_11
      · exact base0_12
    · interval_cases i
      · exact base1_0
      · exact base1_1
      · exact base1_2
      · exact base1_3
      · exact base1_4
      · exact base1_5
      · exact base1_6
      · exact base1_7
      · exact base1_8
      · exact base1_9
      · exact base1_10
      · exact base1_11
      · exact base1_12
  · cases g
    · exact List.all_eq_true.mp edge0_0 _ hi
    · exact List.all_eq_true.mp edge1_0 _ hi
  · cases g
    · exact List.all_eq_true.mp edge0_1 _ hi
    · exact List.all_eq_true.mp edge1_1 _ hi
  · cases g
    · exact List.all_eq_true.mp edge0_2 _ hi
    · exact List.all_eq_true.mp edge1_2 _ hi
  · cases g
    · exact List.all_eq_true.mp edge0_3 _ hi
    · exact List.all_eq_true.mp edge1_3 _ hi
  · cases g
    · exact List.all_eq_true.mp edge0_4 _ hi
    · exact List.all_eq_true.mp edge1_4 _ hi
  · cases g
    · exact List.all_eq_true.mp edge0_5 _ hi
    · exact List.all_eq_true.mp edge1_5 _ hi
  · cases g
    · exact List.all_eq_true.mp edge0_6 _ hi
    · exact List.all_eq_true.mp edge1_6 _ hi
  · cases g
    · exact List.all_eq_true.mp edge0_7 _ hi
    · exact List.all_eq_true.mp edge1_7 _ hi

theorem tagged_twist {z : Pt} (hz : Tagged z) (g : Bool) : Tagged (twist g z) := by
  cases g <;> simp [Tagged,twist] at * <;> omega

def quote (z : Pt) (i : ℕ) (X : Config) := (takeFee z i).charge (bits X)*scale z

theorem twist_quote {z : Pt} (hz : Tagged z) {i : ℕ} (hi : i ∈ dirs)
    (g : Bool) (X : Config) :
    quote (twist g z) (wire g i) (X ∘ twist g) = quote z i X := by
  have hs : scale (twist g z)=scale z := by
    have he : (twist g z == 0)=(z == 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact ⟨fun h => by simpa using congrArg (twist g) h,fun h => by rw [h,twist_zero]⟩
    rw [scale,he]; rfl
  rw [quote,quote,hs,Fee.charge,Fee.charge,
    (fee_spec (tagged_twist hz g) (wire_dir hi g)).1,(fee_spec hz hi).1,
    raw_eq _ _ _ _ (same_fee hz hi g)]
  simp [bits,wire_pos]

end Broadcast.Board.EdgeCost
