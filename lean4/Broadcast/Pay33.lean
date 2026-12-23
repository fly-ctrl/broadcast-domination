import Broadcast.Receiver
import Broadcast.D33

open Broadcast.Branch
namespace Broadcast.D33
set_option maxHeartbeats 5000000
set_option Elab.async false

theorem node_bounds : bills.all (fun b => b.row.cost.valid) = true := by decide +kernel

private theorem part0 : interval (receiver bills 3 29952) 7 0 = true := by decide +kernel
private theorem part1 : interval (receiver bills 3 29952) 7 1 = true := by decide +kernel
private theorem part2 : interval (receiver bills 3 29952) 7 2 = true := by decide +kernel
private theorem part3 : interval (receiver bills 3 29952) 7 3 = true := by decide +kernel
private theorem part4 : interval (receiver bills 3 29952) 7 4 = true := by decide +kernel
private theorem part5 : interval (receiver bills 3 29952) 7 5 = true := by decide +kernel
private theorem part6 : interval (receiver bills 3 29952) 7 6 = true := by decide +kernel
private theorem part7 : interval (receiver bills 3 29952) 7 7 = true := by decide +kernel
private theorem part8 : interval (receiver bills 3 29952) 7 8 = true := by decide +kernel
private theorem part9 : interval (receiver bills 3 29952) 7 9 = true := by decide +kernel
private theorem part10 : interval (receiver bills 3 29952) 7 10 = true := by decide +kernel
private theorem part11 : interval (receiver bills 3 29952) 7 11 = true := by decide +kernel
private theorem part12 : interval (receiver bills 3 29952) 7 12 = true := by decide +kernel
private theorem part13 : interval (receiver bills 3 29952) 7 13 = true := by decide +kernel
private theorem part14 : interval (receiver bills 3 29952) 7 14 = true := by decide +kernel
private theorem part15 : interval (receiver bills 3 29952) 7 15 = true := by decide +kernel
private theorem part16 : interval (receiver bills 3 29952) 7 16 = true := by decide +kernel
private theorem part17 : interval (receiver bills 3 29952) 7 17 = true := by decide +kernel
private theorem part18 : interval (receiver bills 3 29952) 7 18 = true := by decide +kernel
private theorem part19 : interval (receiver bills 3 29952) 7 19 = true := by decide +kernel
private theorem part20 : interval (receiver bills 3 29952) 7 20 = true := by decide +kernel
private theorem part21 : interval (receiver bills 3 29952) 7 21 = true := by decide +kernel
private theorem part22 : interval (receiver bills 3 29952) 7 22 = true := by decide +kernel
private theorem part23 : interval (receiver bills 3 29952) 7 23 = true := by decide +kernel
private theorem part24 : interval (receiver bills 3 29952) 7 24 = true := by decide +kernel
private theorem part25 : interval (receiver bills 3 29952) 7 25 = true := by decide +kernel
private theorem part26 : interval (receiver bills 3 29952) 7 26 = true := by decide +kernel
private theorem part27 : interval (receiver bills 3 29952) 7 27 = true := by decide +kernel
private theorem part28 : interval (receiver bills 3 29952) 7 28 = true := by decide +kernel
private theorem part29 : interval (receiver bills 3 29952) 7 29 = true := by decide +kernel
private theorem part30 : interval (receiver bills 3 29952) 7 30 = true := by decide +kernel
private theorem part31 : interval (receiver bills 3 29952) 7 31 = true := by decide +kernel
private theorem part32 : interval (receiver bills 3 29952) 7 32 = true := by decide +kernel
private theorem part33 : interval (receiver bills 3 29952) 7 33 = true := by decide +kernel
private theorem part34 : interval (receiver bills 3 29952) 7 34 = true := by decide +kernel
private theorem part35 : interval (receiver bills 3 29952) 7 35 = true := by decide +kernel
private theorem part36 : interval (receiver bills 3 29952) 7 36 = true := by decide +kernel
private theorem part37 : interval (receiver bills 3 29952) 7 37 = true := by decide +kernel
private theorem part38 : interval (receiver bills 3 29952) 7 38 = true := by decide +kernel
private theorem part39 : interval (receiver bills 3 29952) 7 39 = true := by decide +kernel
private theorem part40 : interval (receiver bills 3 29952) 7 40 = true := by decide +kernel
private theorem part41 : interval (receiver bills 3 29952) 7 41 = true := by decide +kernel
private theorem part42 : interval (receiver bills 3 29952) 7 42 = true := by decide +kernel
private theorem part43 : interval (receiver bills 3 29952) 7 43 = true := by decide +kernel
private theorem part44 : interval (receiver bills 3 29952) 7 44 = true := by decide +kernel
private theorem part45 : interval (receiver bills 3 29952) 7 45 = true := by decide +kernel
private theorem part46 : interval (receiver bills 3 29952) 7 46 = true := by decide +kernel
private theorem part47 : interval (receiver bills 3 29952) 7 47 = true := by decide +kernel
private theorem part48 : interval (receiver bills 3 29952) 7 48 = true := by decide +kernel
private theorem part49 : interval (receiver bills 3 29952) 7 49 = true := by decide +kernel
private theorem part50 : interval (receiver bills 3 29952) 7 50 = true := by decide +kernel
private theorem part51 : interval (receiver bills 3 29952) 7 51 = true := by decide +kernel
private theorem part52 : interval (receiver bills 3 29952) 7 52 = true := by decide +kernel
private theorem part53 : interval (receiver bills 3 29952) 7 53 = true := by decide +kernel
private theorem part54 : interval (receiver bills 3 29952) 7 54 = true := by decide +kernel
private theorem part55 : interval (receiver bills 3 29952) 7 55 = true := by decide +kernel
private theorem part56 : interval (receiver bills 3 29952) 7 56 = true := by decide +kernel
private theorem part57 : interval (receiver bills 3 29952) 7 57 = true := by decide +kernel
private theorem part58 : interval (receiver bills 3 29952) 7 58 = true := by decide +kernel
private theorem part59 : interval (receiver bills 3 29952) 7 59 = true := by decide +kernel
private theorem part60 : interval (receiver bills 3 29952) 7 60 = true := by decide +kernel
private theorem part61 : interval (receiver bills 3 29952) 7 61 = true := by decide +kernel
private theorem part62 : interval (receiver bills 3 29952) 7 62 = true := by decide +kernel
private theorem part63 : interval (receiver bills 3 29952) 7 63 = true := by decide +kernel

theorem pay_proof : Adequate bills 3 29952 :=
  receiver_ok (by decide +kernel)
    (interval_glue 12 0 (interval_glue 11 0 (interval_glue 10 0 (interval_glue 9 0 (interval_glue 8 0 (interval_glue 7 0 part0 part1) (interval_glue 7 1 part2 part3)) (interval_glue 8 1 (interval_glue 7 2 part4 part5) (interval_glue 7 3 part6 part7))) (interval_glue 9 1 (interval_glue 8 2 (interval_glue 7 4 part8 part9) (interval_glue 7 5 part10 part11)) (interval_glue 8 3 (interval_glue 7 6 part12 part13) (interval_glue 7 7 part14 part15)))) (interval_glue 10 1 (interval_glue 9 2 (interval_glue 8 4 (interval_glue 7 8 part16 part17) (interval_glue 7 9 part18 part19)) (interval_glue 8 5 (interval_glue 7 10 part20 part21) (interval_glue 7 11 part22 part23))) (interval_glue 9 3 (interval_glue 8 6 (interval_glue 7 12 part24 part25) (interval_glue 7 13 part26 part27)) (interval_glue 8 7 (interval_glue 7 14 part28 part29) (interval_glue 7 15 part30 part31))))) (interval_glue 11 1 (interval_glue 10 2 (interval_glue 9 4 (interval_glue 8 8 (interval_glue 7 16 part32 part33) (interval_glue 7 17 part34 part35)) (interval_glue 8 9 (interval_glue 7 18 part36 part37) (interval_glue 7 19 part38 part39))) (interval_glue 9 5 (interval_glue 8 10 (interval_glue 7 20 part40 part41) (interval_glue 7 21 part42 part43)) (interval_glue 8 11 (interval_glue 7 22 part44 part45) (interval_glue 7 23 part46 part47)))) (interval_glue 10 3 (interval_glue 9 6 (interval_glue 8 12 (interval_glue 7 24 part48 part49) (interval_glue 7 25 part50 part51)) (interval_glue 8 13 (interval_glue 7 26 part52 part53) (interval_glue 7 27 part54 part55))) (interval_glue 9 7 (interval_glue 8 14 (interval_glue 7 28 part56 part57) (interval_glue 7 29 part58 part59)) (interval_glue 8 15 (interval_glue 7 30 part60 part61) (interval_glue 7 31 part62 part63))))))

end Broadcast.D33
