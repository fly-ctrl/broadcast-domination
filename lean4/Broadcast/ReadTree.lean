import Broadcast.Cubes
/-! Read a packed sequence of split instructions. Even adversarial
jump lengths only change the proof search, never its validity. -/
namespace Broadcast.Packed.Problem
variable (P : Problem)

theorem pruneD {l u : ℕ} {D C : List Gate}
    (h : P.Proves l u (trim l u D) C) : P.Proves l u D C := by
  intro hv m hl hu hc hg
  have he := h hv m hl hu hc hg
  rwa [Goal,cash_trim hl hu] at he

def check : ℕ → ℕ → ℕ → ℕ → List Gate → List Gate → Bool
  | 0,_,_,_,_,_ => false
  | n+1,code,l,u,D,C =>
    let j := code % 256
    if j < 169 then
      let i := j*6
      let flag := (code >>> 8) % 65536
      let D' := if 32768 ≤ flag then trim l u D else D
      let C' := if 32768 ≤ flag then trim l u C else C
      check n (code >>> 24) l (u ^^^ 2^i) D' C' &&
        check n (code >>> (24 + 8*(flag % 32768))) (l ||| 2^i) u D' C'
    else if j == 169 then P.leaf l u (trim l u D) C
    else if j < 177 then skip l u (j-170) else P.impossible u (j-174)

theorem check_sound {n code l u : ℕ} {D C : List Gate}
    (h : P.check n code l u D C = true) : P.Proves l u D C := by
  induction n generalizing code l u D C with
  | zero => contradiction
  | succ n ih =>
    rw [check] at h
    dsimp only at h
    split at h
    · rw [Bool.and_eq_true] at h
      have he := P.glue ((code%256)*6) (ih h.1) (ih h.2)
      split at he
      · exact P.prune he
      · exact he
    · split at h
      · exact P.pruneD (P.terminal h)
      · split at h
        · intro _ m hl hu hc _; exact False.elim (skipped hl hu hc h)
        · exact P.eliminate h

theorem run (n code l u : ℕ) (D C : List Gate)
    (h : P.check n code l u D C = true) : P.Proves l u D C :=
  P.check_sound h

end Broadcast.Packed.Problem
