import Broadcast.Rectangle
/-! Exceptional grid broadcasts. Each check ranges over the entire
reduced rectangle, using just the nine basis offsets in [-1,1]². -/
namespace Broadcast.Grid.Index

set_option maxHeartbeats 4000000 in
theorem nine_3_3_1 : Covers 3 3 (form 3 1 1 3) :=
  verify9 ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem nine_5_4_3 : Covers 5 5 (form 4 0 3 7) :=
  verify9 ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem nine_6_5_4 : Covers 6 6 (form 5 1 4 8) :=
  verify9 ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem nine_7_7_3 : Covers 7 7 (form 7 3 3 7) :=
  verify9 ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem nine_9_8_5 : Covers 9 9 (form 8 2 5 11) :=
  verify9 ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem nine_3_2_1 : Covers 3 3 (form 2 0 1 5) :=
  verify9 ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem nine_4_4_1 : Covers 4 4 (form 4 0 1 5) :=
  verify9 ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem nine_4_4_3 : Covers 4 4 (form 4 0 3 5) :=
  verify9 ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem nine_5_4_1 : Covers 5 5 (form 4 0 1 7) :=
  verify9 ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem nine_15_14_9 : Covers 15 15 (form 14 4 9 17) :=
  verify9 ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem nine_16_15_10 : Covers 16 16 (form 15 5 10 18) :=
  verify9 ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem nine_8_7_5 : Covers 8 8 (form 7 3 5 9) :=
  verify9 ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem nine_12_11_8 : Covers 12 12 (form 11 3 8 14) :=
  verify9 ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem nine_20_19_12 : Covers 20 20 (form 19 7 12 22) :=
  verify9 ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem nine_28_27_16 : Covers 28 28 (form 27 11 16 30) :=
  verify9 ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem nine_32_31_18 : Covers 32 32 (form 31 13 18 34) :=
  verify9 ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem nine_36_35_20 : Covers 36 36 (form 35 15 20 38) :=
  verify9 ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem nine_42_40_24 : Covers 42 42 (form 40 16 24 46) :=
  verify9 ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem nine_52_49_30 : Covers 52 52 (form 49 19 30 58) :=
  verify9 ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem nine_56_53_32 : Covers 56 56 (form 53 21 32 62) :=
  verify9 ⟨⟨by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by decide +kernel)

end Broadcast.Grid.Index
