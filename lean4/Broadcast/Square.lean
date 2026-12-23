/-!
Section 15, finite square. Coordinates are columns then rows, numbered from zero.
A list presents a set only when the distinctness condition below is proved.
-/
namespace Broadcast.Board

abbrev Site (m n : Nat) := Fin m × Fin n

def gap (i j : Nat) : Nat := (i - j) + (j - i)

def one {m n} (t : Nat) (p q : Site m n) : Nat :=
  t - (gap p.1.val q.1.val + gap p.2.val q.2.val)

def received {m n} (t : Nat) (s : List (Site m n)) (p : Site m n) :=
  (s.map (one t p)).sum

def Valid {m n} (t r : Nat) (s : List (Site m n)) : Prop :=
  s.Nodup ∧ ∀ x : Fin m, ∀ y : Fin n, r ≤ received t s (x,y)

-- Transcription of full/16.txt.
def towers : List (Site 16 16) := [
  (1, 0), (6, 0), (8, 0), (11, 0), (14, 0),
  (3, 1), (5, 1), (12, 1),
  (0, 2), (9, 2), (15, 2),
  (3, 3), (6, 3), (13, 3),
  (1, 4), (7, 4), (10, 4),
  (4, 5), (11, 5), (14, 5),
  (1, 6), (8, 6), (15, 6),
  (0, 7), (2, 7), (5, 7), (12, 7),
  (6, 8), (9, 8),
  (3, 9), (10, 9), (13, 9), (15, 9),
  (0, 10), (7, 10), (14, 10),
  (1, 11), (4, 11), (11, 11),
  (5, 12), (8, 12), (13, 12),
  (2, 13), (9, 13), (15, 13),
  (0, 14), (4, 14), (6, 14), (12, 14),
  (2, 15), (7, 15), (10, 15), (14, 15)
]

set_option maxHeartbeats 8000000 in
theorem witness : towers.length = 53 ∧ Valid 3 3 towers := by
  unfold Valid
  decide +kernel

def readings : List Nat :=
  (List.finRange 16).flatMap fun y =>
    (List.finRange 16).map fun x => received 3 towers (x,y)

set_option maxHeartbeats 8000000 in
theorem histogram : ([3,4,5,6].map fun i => readings.count i) = [141,95,16,4] ∧
    readings.sum = 907 := by decide +kernel

def old (m n : Nat) : Nat := (m+2)*(n+2)/5 - 4

theorem violates : ∃ s : List (Site 16 16), Valid 3 3 s ∧ s.length < old 16 16 := by
  exact ⟨towers, witness.2, witness.1 ▸ by decide⟩

end Broadcast.Board
