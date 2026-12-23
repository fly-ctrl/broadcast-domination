import Broadcast.LaneSet
import Broadcast.Grid
/-! Physical coordinates of the low bits in the padded rectangle. -/
namespace Broadcast.Quarter
open Finset Packed

def field : Finset ℕ := (range 97).filter (fun i => i%11<9)
def inner : Finset ℕ := (range 85).filter (fun i => i%11<8)
def point (i : ℕ) : Grid.Pt := (↑(i%11),↑(i/11))

@[simp] theorem in_field (i : ℕ) : i ∈ field ↔ i%11<9 ∧ i/11<9 := by
  simp [field];omega
@[simp] theorem in_inner (i : ℕ) : i ∈ inner ↔ i%11<8 ∧ i/11<8 := by
  simp [inner];omega
theorem sub_field : inner ⊆ field := by
  intro i hi; simp at hi ⊢;omega

theorem sizes : field.card=81 ∧ inner.card=64 := by decide +kernel
theorem board_eq : board=selectCells field := by decide +kernel
theorem ones_eq : ones=selectCells inner := by decide +kernel
theorem edges_eq :
    col7=selectCells (inner.filter fun i => i%11=7) ∧
    row7=selectCells (inner.filter fun i => i/11=7) ∧
    col6=selectCells (inner.filter fun i => i%11=6) ∧
    center=atom 84 := by decide +kernel

theorem lane_board (i : ℕ) : lane board i = if i∈field then 1 else 0 := by
  rw [board_eq,lane_select]
theorem lane_ones (i : ℕ) : lane ones i = if i∈inner then 1 else 0 := by
  rw [ones_eq,lane_select]
theorem lane_col7 (i : ℕ) : lane col7 i = if i∈inner ∧ i%11=7 then 1 else 0 := by
  simp only [edges_eq.1,lane_select,mem_filter]
theorem lane_row7 (i : ℕ) : lane row7 i = if i∈inner ∧ i/11=7 then 1 else 0 := by
  simp only [edges_eq.2.1,lane_select,mem_filter]
theorem lane_col6 (i : ℕ) : lane col6 i = if i∈inner ∧ i%11=6 then 1 else 0 := by
  simp only [edges_eq.2.2.1,lane_select,mem_filter]

theorem ones_sub : ones ≼ₘ board := by rw [ones_eq,board_eq];exact select_sub sub_field
theorem col_sub : col7 ≼ₘ ones := by rw [edges_eq.1,ones_eq];exact select_sub (filter_subset _ _)
theorem row_sub : row7 ≼ₘ ones := by rw [edges_eq.2.1,ones_eq];exact select_sub (filter_subset _ _)
theorem col6_sub : col6 ≼ₘ ones := by rw [edges_eq.2.2.1,ones_eq];exact select_sub (filter_subset _ _)
theorem center_sub : center ≼ₘ col7 ∧ center ≼ₘ row7 := by
  simp only [sub_iff];decide +kernel

def cells (a : ℕ) := field.filter fun i => lane a i = 1
theorem cells_sub (a : ℕ) : cells a ⊆ field := filter_subset _ _
theorem encode_cells {a : ℕ} (h : a ≼ₘ board) : selectCells (cells a)=a := by
  apply lane_ext
  intro i
  have hv := lane_in (board_eq ▸ h : a ≼ₘ selectCells field) i
  simp only [lane_select,cells,mem_filter]
  by_cases hi : i∈field <;> simp [hi] at hv ⊢
  · split_ifs <;> omega
  · exact hv.symm

theorem cells_select {s : Finset ℕ} (h : s ⊆ field) : cells (selectCells s)=s := by
  ext i
  simp only [cells,mem_filter,lane_select,ite_eq_left_iff]
  by_cases hi : i ∈ s
  · simp [hi,h hi]
  · simp [hi]

theorem cells_card (a : ℕ) : (cells a).card ≤ 81 := (card_le_card (cells_sub a)).trans_eq sizes.1

theorem count_cells {a : ℕ} (h : a ≼ₘ board) : count a=(cells a).card := by
  have hv := cells_card a
  conv_lhs => rw [← encode_cells h]
  exact count_select _ (by omega)

theorem count_mono {a b : ℕ} (h : a ≼ₘ b) (hb : b ≼ₘ board) : count a ≤ count b := by
  rw [count_cells hb,count_cells (h.trans hb)]
  apply card_le_card
  intro i hi
  rw [cells,mem_filter] at hi ⊢
  have he := (lane_below h i).le
  have hu := (lane_below hb i).le
  rw [lane_board,if_pos hi.1] at hu
  exact ⟨hi.1,by omega⟩

theorem cell_lane {a : ℕ} (ha : a ≼ₘ board) (i : ℕ) :
    lane a i=if i∈cells a then 1 else 0 := by
  conv_lhs => rw [← encode_cells ha,lane_select]

theorem cell_binary {a : ℕ} (ha : a ≼ₘ board) (i : ℕ) :
    lane a i ≤ 1 := by rw [cell_lane ha];split <;> omega

theorem cells_mono {a b : ℕ} (h : a ≼ₘ b) (hb : b ≼ₘ board) : cells a ⊆ cells b := by
  intro i hi
  have he := (lane_below h i).le
  rw [cell_lane hb,cell_lane (h.trans hb),if_pos hi] at he
  split at he
  · assumption
  · omega

theorem mask_atom {i : ℕ} (hi : i ∈ field) : atom i ≼ₘ board := by
  rw [board_eq,atom_bit]
  intro k hk
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at hk
  exact (selected_bit _ _).mpr ⟨i,hi,hk.symm⟩

theorem cells_atom {i : ℕ} (hi : i ∈ field) : cells (atom i) = {i} := by
  simpa [selectCells] using cells_select (singleton_subset_iff.mpr hi)

theorem cell_test {a : ℕ} (ha : a ≼ₘ board) {i : ℕ} :
    i∈cells a ↔ a.testBit (11*i)=true := by
  conv_rhs => rw [←encode_cells ha,selected_bit]
  simp

end Broadcast.Quarter
