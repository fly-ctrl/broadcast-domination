import Broadcast.Relabel

/-! A relabeling proof for the receiver charges, including both
directions of the dictionary lookup. No well-formedness or ordering
property of the search trees is assumed. -/
namespace Broadcast.Packed

def Dict.check (w : Wiring) (src other : Dict) : Bool := match src with
  | .empty => true
  | .step k v l r =>
    other.atKey (move k w) (v+1) == v && l.check w other && r.check w other

theorem Dict.actual (a : Dict) (m d v : ℕ) (h : a.atKey m (v+1) = v) :
    a.atKey m d = v := by
  induction a with
  | empty => simp [atKey] at h
  | step k i l r il ir =>
    rw [atKey] at h ⊢
    cases hc : m == k <;> simp only [hc,cond_true,cond_false] at h ⊢
    · by_cases hl : m < k
      · rw [if_pos hl] at h ⊢; exact il h
      · rw [if_neg hl] at h ⊢; exact ir h
    · exact h

theorem Dict.hit {w : Wiring} {a b : Dict} (h : a.check w b = true) (m d : ℕ)
    (hne : a.atKey m d ≠ d) : b.atKey (move m w) d = a.atKey m d := by
  induction a with
  | empty => exact (hne rfl).elim
  | step k v l r il ir =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at h
    rw [atKey] at hne ⊢
    by_cases hm : m = k
    · subst k
      simp only [beq_self_eq_true,cond_true]
      exact actual b _ _ _ h.1.1
    simp only [beq_eq_false_iff_ne.mpr hm,cond_false] at hne ⊢
    by_cases hl : m < k
    · rw [if_pos hl] at hne ⊢; exact il h.1.2 hne
    · rw [if_neg hl] at hne ⊢; exact ir h.2 hne

theorem Dict.exchange {w : Wiring} {a b : Dict} {m n : ℕ}
    (h : a.check w b = true) (h' : b.check w a = true)
    (hf : Full w small) (hs : Mirror w) (hr : Rel w m n)
    (hm : m ≼ₘ small) (hn : n ≼ₘ small) (d : ℕ) : a.atKey m d = b.atKey n d := by
  by_cases ha : a.atKey m d = d
  · by_cases hb : b.atKey n d = d
    · exact ha.trans hb.symm
    · have he := hit h' _ _ hb
      rwa [(hr.back hs).move_eq hf hm] at he
  · have he := hit h _ _ ha
    rw [hr.move_eq hf hn] at he
    exact he.symm

attribute [local irreducible] sig weight extract small big
namespace Motion

def Standard (f : Motion) :=
  Full f.inner small ∧ Mirror f.inner ∧ f.inner.map Prod.fst = localIDs ∧
  (f.inner.map Prod.snd).Perm localIDs ∧
  f.inner.all (fun p => weight p.1 == weight p.2) = true ∧ (504,504) ∈ f.wires

instance (f : Motion) : Decidable (Standard f) := by unfold Standard; infer_instance

theorem same_signal {f : Motion} (hs : f.Standard) {m n : ℕ} (h : Rel f.inner m n)
    (hm : m ≼ₘ small) (hn : n ≼ₘ small) : sig n = sig m := by
  obtain ⟨_,_,h₁,h₂,h₃,_⟩ := hs
  rw [dot hn,dot hm,tally,tally,← h₁]
  rw [← (List.Perm.map (fun i => if m.testBit i then weight i else 0) (h₂.trans (List.Perm.of_eq h₁.symm))).sum_eq,
    List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨i,j⟩ hi
  have he := List.all_eq_true.mp h₃ (i,j) hi
  change (weight i == weight j) = true at he
  rw [beq_iff_eq] at he
  simp only [Function.comp_apply,h i j hi,he]

def mate (f : Motion) (R : List Row) (d : Row) : Row :=
  (R.find? (fun e => f.inner.contains (d.id,e.id))).getD d

theorem mate_mem (f : Motion) {R : List Row} {d : Row} (hd : d ∈ R) : f.mate R d ∈ R := by
  unfold mate
  cases he : R.find? (fun e => f.inner.contains (d.id,e.id)) with
  | none => exact hd
  | some e => exact List.mem_of_find?_eq_some he

def paired (f : Motion) (d e : Row) : Bool :=
  d.amt == e.amt && f.inner.all (fun p => f.wires.contains (d.pos+p.1,e.pos+p.2)) &&
  e.exceptions.check f.inner d.exceptions && d.exceptions.check f.inner e.exceptions

def Pairs (f : Motion) (R : List Row) :=
  ((R.map (f.mate R)).map Row.id).Perm localIDs ∧
  R.all (fun d => f.paired d (f.mate R d)) = true

instance (f : Motion) (R : List Row) : Decidable (Pairs f R) := by unfold Pairs; infer_instance

theorem reorder {f : Motion} {R : List Row} (h : f.Pairs R) (hl : Layout R) :
    (R.map (f.mate R)).Perm R := by
  have he := h.1.trans (List.Perm.of_eq hl.1.symm)
  have hn : (R.map Row.id).Nodup := by rw [hl.1]; decide +kernel
  have ht : ∀ d ∈ R.map (f.mate R), d ∈ R := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    exact mate_mem f he
  rw [List.perm_ext_iff_of_nodup (List.Nodup.of_map _ (he.nodup_iff.mpr hn))
    (List.Nodup.of_map _ hn)]
  intro d
  refine ⟨ht d,fun hd => ?_⟩
  have hh := he.mem_iff.mpr (List.mem_map_of_mem (f := Row.id) hd)
  obtain ⟨e,he',heq⟩ := List.mem_map.mp hh
  exact List.inj_on_of_nodup_map hn (ht e he') hd heq ▸ he'

theorem same_row {f : Motion} (hs : f.Standard) {m n : ℕ} (h : Rel f.wires m n) {d e : Row}
    (hp : f.paired d e = true) (a : Scale) :
    sig (extract n d.pos) = sig (extract m e.pos) ∧
    a.fee d (extract n d.pos) (sig (extract n d.pos)) =
    a.fee e (extract m e.pos) (sig (extract m e.pos)) := by
  simp only [paired,Bool.and_eq_true,beq_iff_eq] at hp
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := hp
  have he : Rel f.inner (extract m e.pos) (extract n d.pos) := by
    intro i j hij
    have hi : small.testBit i = true := by
      rw [← hs.1.2,test_word]; exact List.mem_map.mpr ⟨(i,j),hij,rfl⟩
    have hj : small.testBit j = true := by
      rw [← small_ids,test_word,← hs.2.2.2.1.mem_iff]; exact List.mem_map.mpr ⟨(i,j),hij,rfl⟩
    have hr := h (d.pos+i) (e.pos+j) (List.contains_iff_mem.mp (List.all_eq_true.mp hb _ hij))
    rw [extract,extract,Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftRight,hi,hj,hr]
  have hv := same_signal hs he (ext_small _ _) (ext_small _ _)
  refine ⟨hv,?_⟩
  rw [hv,Scale.fee,Scale.fee,Scale.base,Scale.base,ha]
  rw [Dict.exchange hc hd hs.1 hs.2.1 he (ext_small _ _) (ext_small _ _)]

theorem income_sum (a : Scale) (m : ℕ) (R : List Row) :
    a.income m R = (R.map fun d => a.fee d (extract m d.pos) (sig (extract m d.pos))).sum := by
  induction R with
  | nil => simp [Scale.income]
  | cons d R ih => simp only [Scale.income,List.map_cons,List.sum_cons,ih]

theorem change_sum {α : Type} (g h : α → ℕ) {u : α → α} {L : List α}
    (hp : (L.map u).Perm L) (hh : ∀ d ∈ L, g d = h (u d)) :
    (L.map g).sum = (L.map h).sum := by
  refine Eq.trans ?_ (hp.map h).sum_eq
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left hh)

attribute [local irreducible] Scale.fee mate

theorem preserve {f : Motion} (hs : f.Standard) {m n : ℕ} (h : Rel f.wires m n)
    {P : Problem} (hl : Layout P.rows) (hp : f.Pairs P.rows) (hg : P.Good m) :
    P.Good n ∧ P.a.income n P.rows = P.a.income m P.rows := by
  have hx (d : Row) (hd : d ∈ P.rows) :=
    same_row (d := d) (e := f.mate P.rows d) hs h (List.all_eq_true.mp hp.2 d hd) P.a
  refine ⟨⟨(h _ _ hs.2.2.2.2.2).trans hg.1,fun d hd => ?_⟩,?_⟩
  · rw [(hx d hd).1]
    exact hg.2 _ (mate_mem _ hd)
  · rw [income_sum P.a n,income_sum P.a m]
    exact change_sum _ _ (reorder hp hl) (fun d hd => (hx d hd).2)

end Motion
end Broadcast.Packed
