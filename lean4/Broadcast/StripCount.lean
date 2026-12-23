import Broadcast.ZeroExcess
/-! §19. A floor-sum proof of the four line counts. Crossing a
window of width h counts a difference of two integral quotients.
A shift by the step d telescopes, even when d is negative. -/
open Finset
open scoped Classical
noncomputable section
namespace Broadcast.Grid
namespace Strip
variable {n h : ℕ} {z d a : ℤ}

def floors (n : ℕ) (d z : ℤ) := ∑ i∈range n, (z+i*d)/(n:ℤ)
def strip (n : ℕ) (a : ℤ) (h : ℕ) := cyclic n a (Ico 0 (h:ℤ))

theorem floor_next (hn : 0<n) (d z : ℤ) :
    floors n d (z+d) = floors n d z + d := by
  let f (i : ℕ) := (z+i*d)/(n:ℤ)
  have he (i : ℕ) : (z+d+i*d)/(n:ℤ)=f (i+1) := by
    dsimp [f];ring_nf
  have h0 : f 0=z/(n:ℤ) := by simp [f]
  have hl : f n=z/(n:ℤ)+d := by
    unfold f;rw [Int.add_mul_ediv_left _ _ (by omega)]
  have hx := sum_range_succ' f n
  rw [sum_range_succ,h0,hl] at hx
  unfold floors
  simp_rw [he]
  change _=(∑ i∈range n, f i) + d
  omega

theorem floor_shift (hn : 0<n) (d z i : ℤ) :
    floors n d (z+i*d)=floors n d z+i*d := by
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih => rw [add_mul,one_mul,← add_assoc,floor_next hn,ih,add_assoc]
  | pred i ih =>
    have he := floor_next hn d (z+(-(i:ℤ)-1)*d)
    rw [show z+(-(i:ℤ)-1)*d+d=z+(-(i:ℤ))*d by ring,ih] at he
    conv_rhs => rw [sub_mul,one_mul]
    omega

theorem floor_turn (hn : 0<n) (d z i : ℤ) :
    floors n d (z+(n:ℤ)*i)=floors n d z+(n:ℤ)*i := by
  have he (j : ℕ) : (z+(n:ℤ)*i+j*d)/(n:ℤ)=(z+j*d)/(n:ℤ)+i := by
    rw [add_right_comm,Int.add_mul_ediv_left _ _ (by omega)]
  unfold floors
  simp_rw [he]
  simp [sum_add_distrib]

theorem count_one (hn : 0<n) (hh : h≤n) (p : Pt) (a : ℤ) :
    (bit (strip n a h) p:ℤ) =
    (p.1-a*p.2)/(n:ℤ) - (p.1-a*p.2-h)/(n:ℤ) := by
  let z := p.1-a*p.2
  have h₀ : (0:ℤ)<n := by omega
  have ha := Int.emod_nonneg z h₀.ne'
  have hb := Int.emod_lt_of_pos z h₀
  have hz : (z-h)/(n:ℤ)=(z%(n:ℤ)-h)/(n:ℤ)+z/(n:ℤ) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv z (n:ℤ),show z%(n:ℤ)+n*(z/(n:ℤ))-h =
      z%(n:ℤ)-h+n*(z/(n:ℤ)) by ring,Int.add_mul_ediv_left _ _ h₀.ne']
  change (↑(if p∈strip n a h then (1:ℕ) else 0):ℤ) = z/(n:ℤ)-(z-h)/(n:ℤ)
  have hm : p∈strip n a h ↔ z%(n:ℤ) < h := by
    simp [strip,cyclic,res,z] at *; exact fun _ => ha
  rw [hz]
  by_cases hx : z%(n:ℤ)<h
  · rw [if_pos (hm.mpr hx)]
    have hd : (z%(n:ℤ)-h)/(n:ℤ) = -1 := by
      have he : (z%(n:ℤ)-h+n*1)/(n:ℤ)=0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      rw [Int.add_mul_ediv_left _ _ h₀.ne'] at he;omega
    rw [hd];omega
  · have hd : (z%(n:ℤ)-h)/(n:ℤ)=0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [if_neg (mt hm.mp hx),hd];simp

theorem line (hn : 0<n) (hh : h≤n) (a : ℤ) (u : Pt)
    (hi : ∃ i j : ℤ, (h:ℤ)=i*(u.1-a*u.2)+n*j) (p : Pt) :
    ∑ k∈range n, bit (strip n a h) (p+k • u)=h := by
  obtain ⟨i,j,he⟩ := hi
  let z := p.1-a*p.2
  let d := u.1-a*u.2
  have hq (k : ℕ) : (p+k • u).1-a*(p+k • u).2=z+k*d := by
    simp [z,d];ring
  have hf : floors n d z = floors n d (z-h)+h := by
    have hu : z=z-h+i*d+n*j := by dsimp [d];rw [he];ring
    conv_lhs => rw [hu,floor_turn hn,floor_shift hn]
    change (h:ℤ)=i*d+n*j at he
    omega
  apply Int.ofNat_inj.mp
  rw [Nat.cast_sum]
  simp_rw [count_one hn hh,hq,show ∀ k : ℕ, z+(k:ℤ)*d-h=z-h+k*d by intro k;ring]
  rw [sum_sub_distrib]
  exact sub_eq_iff_eq_add'.mpr hf

end Strip
end Broadcast.Grid
end
