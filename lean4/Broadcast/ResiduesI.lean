import Broadcast.Survive
/-! Counting the sufficient exclusions and listing the diagonal complement. -/
namespace Broadcast.Grid.Index

def excluded (f : ℕ) := (Finset.range 64).filter fun a : ℕ => ¬Survives (3*(a:ℤ)+f)

set_option maxHeartbeats 5000000 in
theorem excluded_small : ∀ f : Fin 192,
    (excluded f).card = if f.val%3=0 then 56 else 52 := by decide +kernel

theorem excluded_card (f : ℕ) : (excluded f).card = if f%3=0 then 56 else 52 := by
  have hh : excluded f = excluded (f%192) := by
    ext a
    simp only [excluded,Finset.mem_filter]
    rw [show 3*(a:ℤ)+f=3*a+((f%192:ℕ):ℤ)+192*((f/192:ℕ):ℤ) by omega,survives_periodic]
  rw [hh,excluded_small ⟨f%192,by omega⟩]
  simp [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 192)]

theorem remaining : ((Finset.range 64).filter fun a : ℕ => Survives (3*(a:ℤ))) =
    {4,14,18,24,40,46,50,60} := by decide +kernel

theorem difference (t f : ℕ) (hf : f ≤ t) :
    Survives (C t (t-f)) ↔ Survives (3*((t%64:ℕ):ℤ)+f) := by
  rw [show C t (t-f)=3*((t%64:ℕ):ℤ)+f+192*((t/64:ℕ):ℤ) by unfold C; omega,survives_periodic]

end Broadcast.Grid.Index
