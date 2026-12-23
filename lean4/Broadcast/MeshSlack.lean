import Broadcast.PlaneCopies
import Broadcast.Slack
/-! Choose the recurrent finite window first and the mesh second.
All estimates after sampling only require the displayed finite patch. -/
open Filter Topology Finset
noncomputable section
namespace Broadcast.Plane
open Long

def mesh (L : ℝ) (p : Pt) : P := Grid.twist (pixel L p)

theorem mesh_slack {t r n ε : ℝ} {S Z : Finset Pt}
    (hh : 40*((S.card:ℝ)*((2*t-r)^2+r^2/4)-8*n^2) < (Z.card:ℝ)*ε) :
    ∀ᶠ L : ℝ in atTop,
      40*((S.card:ℝ)*((L*(2*t-r)+7)^2+(L*r)^2/4)-8*(L*n-1)^2) < (Z.card:ℝ)*(ε*L^2) := by
  have hz (k : ℝ) : Tendsto (fun L : ℝ => k/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₁ : Tendsto (fun L : ℝ => 8*(n-1/L)^2) atTop (𝓝 (8*n^2)) := by
    simpa using (((tendsto_const_nhds (x := n)).sub (hz 1)).pow 2).const_mul 8
  have h₂ : Tendsto (fun L : ℝ => (S.card:ℝ)*((2*t-r+7/L)^2+r^2/4))
      atTop (𝓝 (S.card*((2*t-r)^2+r^2/4))) := by
    simpa using ((((tendsto_const_nhds (x := 2*t-r)).add (hz 7)).pow 2).add_const
      (r^2/4)).const_mul (S.card:ℝ)
  filter_upwards [eventually_gt_atTop 0,((h₂.sub h₁).const_mul 40).eventually
    (eventually_lt_nhds hh)] with L hL hl
  have hm := mul_lt_mul_of_pos_right hl (show 0<L^2 by positivity)
  rw [← mul_assoc (Z.card:ℝ) ε]
  apply lt_of_eq_of_lt _ hm
  field_simp

structure Scale (t r L : ℝ) (a : Params) : Prop where
  pos : 0 < L
  lower : L*(2*t-r) ≤ (a.D:ℝ)
  upper : (a.D:ℝ) ≤ L*(2*t-r)+7
  rlow : L*r-1 ≤ (a.r:ℝ)
  rhigh : (a.r:ℝ) ≤ L*r

variable {t r L B ε : ℝ} {T : Set Pt} {p : Pt} {S Z : Finset Pt}

theorem measure_slack (hr : 0 < r) (hd : 80*r ≤ 2*t-r)
    {n : ℝ} (hp : 0<n) (hu : Z ⊆ S)
    (hc : ∀ y ∈ square (n+14*r), r ≤ ∑ q ∈ S, power t y q)
    (hh : 40*((S.card:ℝ)*((2*t-r)^2+r^2/4)-8*n^2) < (Z.card:ℝ)*ε) :
    ∀ᶠ L : ℝ in atTop, ∃ (a : Params) (V : Finset P), Scale t r L a ∧
      Set.InjOn (mesh L) (S:Set Pt) ∧ a.SmallSlack V (S.image (mesh L)) (Z.image (mesh L)) (ε*L^2) := by
  have ht : 0<t := by linarith
  have hm : Tendsto (fun L : ℝ => L*r) atTop atTop := tendsto_id.atTop_mul_const hr
  have hk : Tendsto (fun L : ℝ => L*n) atTop atTop := tendsto_id.atTop_mul_const hp
  filter_upwards [separate_pixels S, eventually_gt_atTop 0,mesh_slack hh,
    hm.eventually (eventually_ge_atTop 2),hk.eventually (eventually_ge_atTop 1)] with L hi hL hh' hs hN
  obtain ⟨hb,hg⟩ := scaled_params hL hr hd hs
  let a := Grid.params _ _ hb hg
  let W := Grid.box ⌊L*n⌋₊
  have hi' : Set.InjOn (mesh L) (S:Set Pt) := fun _ hx _ hy he => hi hx hy (Grid.twist_inj he)
  have hc' := Grid.tested_image (n:=⌊L*n⌋₊) a rfl rfl (pixel_cover hL hp.le hr.le hi hc)
  have he : S.image (mesh L) = (S.image (pixel L)).image Grid.twist := by rw [image_image]; rfl
  have hf := Nat.floor_le (mul_nonneg hL.le hr.le)
  have ht' := Nat.le_ceil (L*t)
  have hf' := Nat.lt_floor_add_one (L*r)
  have ht'' := Nat.ceil_lt_add_one (mul_nonneg hL.le ht.le)
  refine ⟨a,W.image Grid.twist,⟨hL,?_,?_,?_,?_⟩,hi',⟨Grid.valid_image _,?_,?_,image_mono _ hu,?_⟩⟩
  · dsimp [a,Grid.params]; push_cast; linarith only [hf,ht']
  · dsimp [a,Grid.params]; push_cast; linarith only [hf',ht'']
  · dsimp [a,Grid.params]; push_cast; linarith only [hf']
  · dsimp [a,Grid.params]; push_cast; exact hf
  · rw [he]; exact Grid.valid_image _
  · rw [he]; exact hc'
  · have hd' := mul_le_mul_of_nonneg_left (scaled_den hL hr hd hs) (Nat.cast_nonneg S.card)
    have hf'' : (L*n-1)^2 ≤ (⌊L*n⌋₊:ℝ)^2 := pow_le_pow_left₀ (by linarith)
      (by linarith only [Nat.lt_floor_add_one (L*n)]) _
    simp only [Params.slack,Long.area,card_image_of_injOn hi',card_image_of_injOn (hi'.mono
      (show (Z : Set Pt) ⊆ (S : Set Pt) from hu)),card_image_of_injective _ Grid.twist_inj,
      W,Grid.box_card,a,Grid.params,Int.toNat_natCast]
    push_cast at hd' ⊢
    linarith only [hd',hf'',hh']

theorem LongOpt.mesh_copies (h : LongOpt t r T) (hp : p ∈ T) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ S Z, Patch T p B S Z ∧ ∀ᶠ L : ℝ in atTop, ∃ (a : Params) (V : Finset P),
      Scale t r L a ∧ Set.InjOn (mesh L) (S:Set Pt) ∧
      a.SmallSlack V (S.image (mesh L)) (Z.image (mesh L)) (ε*L^2) := by
  obtain ⟨n,hn,S,Z,hz,hc,hh⟩ := h.window hp hB hε
  exact ⟨_,_,hz,measure_slack h.hr h.hd hn hz.sub hc hh⟩

end Broadcast.Plane
end
