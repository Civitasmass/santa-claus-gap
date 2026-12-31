module

public import SantaClausGap.Prices

/-! Section 3. Residual configurations and the three stops. -/

@[expose] public section

noncomputable section
open Finset
namespace SantaClausGap
open State

variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
  {inst : Instance P I} {p : PriceParams} {a b c i j x y : I} {S T K D : Finset I}
  {A B C : State inst} {v w u z : Bundle inst 1} {Q : Finset P} {q : P}
  {φ : I → ℝ} {n : ℕ}

omit [Fintype I] in
theorem NN.extra (h : NN φ) (hi : i ∈ S) (hw : i ∈ T) :
    mass φ (S ∪ T) ≤ mass φ S + mass φ (T.erase i) := by
  linarith only [h.shared hi hw,mass_erase φ hw]

theorem g_private (p : PriceParams) (hi : i ∈ w.items) :
    mass (g p inst) (w.items.erase i) ≤ p.s := by
  have ht := mul_le_mul_of_nonneg_left (w.drop hi).le (show 0 ≤ p.s by linarith [p.s_bounds.1])
  rw [mul_one] at ht
  exact (gSlope p inst _).trans ht

theorem g_add (p : PriceParams) (e : A.Adj v w) :
    mass (g p inst) (v.items ∪ w.items) ≤ mass (g p inst) v.items + p.s := by
  obtain ⟨i,hi,hw⟩ := e.meet
  exact ((gNN p inst).extra hi hw).trans (add_le_add le_rfl (g_private p hw))

theorem g_private_half (p : PriceParams) (hi : i ∈ w.items) (hx : 1 / 2 ≤ inst.val i) :
    mass (g p inst) (w.items.erase i) ≤ 13 / 2 := by
  by_cases h : 3 ≤ (w.items.erase i).card
  · have ht := w.private_le_size hi (by decide : 2 ≤ 3) h
    norm_num at ht
    linarith only [ht,hx,gEight p inst (w.items.erase i)]
  have hc : ((w.items.erase i).card : ℝ) ≤ 2 := by exact_mod_cast (by omega :
    (w.items.erase i).card ≤ 2)
  linarith only [hc,gQuarter p inst (w.items.erase i),w.drop hi]

theorem g_private_large (p : PriceParams) (hi : i ∈ w.items) (hc : 3 ≤ w.items.card) :
    mass (g p inst) (w.items.erase i) ≤ 12 * (1 - inst.val i) + 2 * p.δ := by
  by_cases h : 3 ≤ (w.items.erase i).card
  · have ht := w.private_le_size hi (by decide : 2 ≤ 3) h
    norm_num at ht
    linarith only [ht,p.δ_bounds.1,gEight p inst (w.items.erase i)]
  have he : (w.items.erase i).card = 2 := by rw [card_erase_of_mem hi] at *; omega
  have ht := w.private_le_size hi (by decide : 2 ≤ 2) he.ge
  have hg := gAffine p inst (w.items.erase i)
  rw [he] at hg
  norm_num at ht hg
  linarith

private theorem U_three (p : PriceParams) (hc : v.items.card = 3)
    (hi : i ∈ v.items) (hw : i ∈ w.items) :
    mass (g p inst) v.items + mass (g p inst) (w.items.erase i) ≤ 65 / 4 := by
  have hv := gQuarter p inst v.items
  rw [hc] at hv
  norm_num at hv
  have hm := v.M_bound p hc.ge
  have hd := v.lt_add hi
  by_cases hx : inst.val i ≤ 1 / 4
  · linarith only [hv,hd,hx,g_private p hw,p.s_lt]
  have hh := gQuarter p inst (w.items.erase i)
  have hq := w.drop hw
  have hg := gEight p inst (w.items.erase i)
  rcases lt_trichotomy (w.items.erase i).card 3 with h|h|h
  · have h' : ((w.items.erase i).card : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ h
    linarith
  · rw [h] at hh
    have ht := w.private_le_size hw (by decide : 2 ≤ 3) h.ge
    norm_num at hh ht
    rcases le_total (inst.val i) (11/24) with h'|h' <;> linarith
  · have ht := w.private_le_size hw (by decide : 2 ≤ 4) h
    norm_num at ht
    linarith

private theorem U_four (p : PriceParams) (hc : v.items.card = 4)
    (ha : a ∈ v.items) (hx : 1 / 2 ≤ inst.val a) (hi : i ∈ v.items) (hw : i ∈ w.items) :
    mass (g p inst) v.items + mass (g p inst) (w.items.erase i) ≤ 65 / 4 := by
  have hv := gQuarter p inst v.items
  rw [hc] at hv
  norm_num at hv
  by_cases ht : inst.val i ≤ 5 / 24
  · linarith only [ht,hv,v.lt_add hi,g_private p hw,p.s_lt]
  have h := v.private_le_size ha (by decide : 2 ≤ 3) (by rw [card_erase_of_mem ha,hc])
  norm_num at h
  have he := mass_erase inst.val ha
  by_cases hn : 6 ≤ (w.items.erase i).card
  · have ht' := w.private_le_size hw (by decide : 2 ≤ 6) hn
    norm_num at ht'
    linarith only [hv,hx,h,he,ht',ht,gEight p inst (w.items.erase i)]
  have h' : ((w.items.erase i).card : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ (lt_of_not_ge hn)
  linarith only [hv,hx,h,he,h',gQuarter p inst (w.items.erase i),w.drop hw]

/-- Single-explosion bound at the first price. -/
theorem U_bound (p : PriceParams) (hc : 3 ≤ v.items.card)
    (ha : a ∈ v.items) (hx : 1 / 2 ≤ inst.val a) (hi : i ∈ v.items) (hw : i ∈ w.items) :
    mass (g p inst) (v.items ∪ w.items) ≤ 65 / 4 := by
  apply ((gNN p inst).extra hi hw).trans
  by_cases h3 : v.items.card = 3
  · exact U_three p h3 hi hw
  by_cases h4 : v.items.card = 4
  · exact U_four p h4 ha hx hi hw
  have hb := (g_private p hw).trans p.s_lt.le
  by_cases h5 : v.items.card = 5
  · have ht := v.private_le_size ha (by decide : 2 ≤ 4) (by rw [card_erase_of_mem ha,h5])
    have hg := gQuarter p inst v.items
    rw [h5] at hg
    norm_num at hg ht
    linarith only [hb,ht,hx,hg,mass_erase inst.val ha]
  have ht := v.private_le_size ha (by decide : 2 ≤ 5) (by rw [card_erase_of_mem ha]; omega)
  norm_num at ht
  have hh : g p inst a ≤ 6 * inst.val a + p.δ := g_δ p _
  linarith only [hb,ht,hx,hh,p.δ_bounds.2,mass_erase (g p inst) ha,gEight p inst (v.items.erase a)]

/-- A player's thin desired residual. -/
structure Residual (Z : StoppedState inst Q φ) (q : P) (S : Finset I) : Prop where
  label : q ∈ Q
  wants : S ⊆ inst.desires q
  thin : Thin inst S
  free : Disjoint S Z.W

def HasFamily (A : State inst) (q : P) (S : Finset I) (n : ℕ) : Prop :=
  ∃ K ⊆ S, K.card = n ∧ Family A q K

variable {Z : StoppedState inst Q φ}

theorem residual_iff (hq : q ∈ Q) :
    Residual Z q S ↔ S ⊆ inst.desires q \ (fats inst Q ∪ Z.W) := by
  constructor
  · intro r i hi
    refine mem_sdiff.mpr ⟨r.wants hi,fun h => ?_⟩
    rcases mem_union.mp h with hf|hw
    · exact (r.thin _ hi).not_ge (mem_filter.mp hf).2
    exact disjoint_left.mp r.free hi hw
  intro hs
  have hd : S ⊆ inst.desires q := hs.trans sdiff_subset
  refine ⟨hq,hd,?_,disjoint_left.mpr fun i hi hw => (mem_sdiff.mp (hs hi)).2
    (mem_union_right _ hw)⟩
  intro i hi
  apply lt_of_not_ge
  intro hf
  exact (mem_sdiff.mp (hs hi)).2 (mem_union_left _
    (mem_filter.mpr ⟨mem_biUnion.mpr ⟨q,hq,hd hi⟩,hf⟩))

theorem ThinCLP.residual {R : ℝ} (t : ThinCLP inst Q R) (hq : q ∈ Q)
    (hc : t.x q S ≠ 0) (Z : StoppedState inst Q φ) : Residual Z q (S \ Z.W) := by
  obtain ⟨hs,ht,_⟩ := t.support _ hq S hc
  exact ⟨hq,sdiff_subset.trans hs,ht.sub sdiff_subset,disjoint_left.mpr
    fun _ hi => (mem_sdiff.mp hi).2⟩

theorem Residual.sub (r : Residual Z q S) (ht : T ⊆ S) : Residual Z q T :=
  ⟨r.label,ht.trans r.wants,r.thin.sub ht,disjoint_of_subset_left ht r.free⟩

theorem Residual.vertex (r : Residual Z q S) (ht : T ⊆ S) (hm : MinimalBundle inst 1 q T) :
    ∃ v ∈ Z.A.V, v.player = q ∧ v.items = T := by
  let v : Bundle inst 1 := ⟨(q,T),hm⟩
  exact ⟨v,Z.ready.present v r.label (r.thin.sub ht) (disjoint_of_subset_left ht r.free),rfl,rfl⟩

theorem Residual.copy (r : Residual Z q S) (hw : w.items ⊆ S) :
    ∃ v ∈ Z.A.V, v.player = q ∧ v.items = w.items :=
  r.vertex hw ⟨hw.trans r.wants,w.minimal.2⟩

theorem Residual.pair (r : Residual Z q S) (ha : a ∈ S) (hb : b ∈ S)
    (hn : a ≠ b) (hv : 1 ≤ inst.val a + inst.val b) :
    ∃ v ∈ Z.A.V, v.player = q ∧ Pair v a b := by
  have hs : ({a,b} : Finset I) ⊆ S := insert_subset ha (singleton_subset_iff.mpr hb)
  have hm : MinimalBundle inst 1 q {a,b} := by
    refine ⟨hs.trans r.wants,by simpa [mass,hn],fun T ht => ?_⟩
    have hc := card_lt_card ht
    rw [card_pair hn] at hc
    rcases T.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · norm_num
    have he := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by rw [card_singleton]; omega)
    have := r.thin _ (hs (ht.1 hi))
    simpa [← he]
  obtain ⟨v,hv,hq,he⟩ := r.vertex hs hm
  exact ⟨v,hv,hq,hn,he⟩

theorem Residual.family (r : Residual Z q S) (hk : K ⊆ S)
    (h : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → 1 ≤ inst.val a + inst.val b) :
    Family Z.A q K := fun a ha b hb hn => r.pair (hk ha) (hk hb) hn (h a ha b hb hn)

theorem Family.ge (t : Family A q K) (ha : a ∈ K) (hb : b ∈ K) (hn : a ≠ b) :
    1 ≤ inst.val a + inst.val b := by
  obtain ⟨_,_,_,h⟩ := t _ ha _ hb hn
  exact h.ge

theorem Family.thin (t : Family Z.A q K) (hk : 2 ≤ K.card) : Thin inst K := by
  intro a ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (K.erase a).card by rw [card_erase_of_mem ha]; omega)
  obtain ⟨hn,hb⟩ := mem_erase.mp hb
  obtain ⟨v,hv,_,tv⟩ := t _ ha _ hb hn.symm
  exact Z.ready.thin _ hv _ tv.left

/-- A shortest descending prefix, with ties allowed in either order. -/
structure Prefix (S : Finset I) (v : Bundle inst 1) (i : I) : Prop where
  sub : v.items ⊆ S
  last : i ∈ v.items
  least : ∀ j ∈ v.items, inst.val i ≤ inst.val j
  later : ∀ j ∈ S, j ∉ v.items → inst.val j ≤ inst.val i

/-- Removing the least item from the first crossing drops the sum below one.
    Removing any other item drops at least as much. -/
theorem prefix_minimal (hs : S ⊆ inst.desires q) (hi : i ∈ S)
    (h : 1 ≤ mass inst.val S) (he : mass inst.val (S.erase i) < 1)
    (low : ∀ j ∈ S, inst.val i ≤ inst.val j) : MinimalBundle inst 1 q S := by
  refine ⟨hs,h,fun D hd => ?_⟩
  obtain ⟨j,hj⟩ := sdiff_nonempty.mpr hd.2
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  have hd' : D ⊆ S.erase j := subset_erase.mpr ⟨hd.1,hj'⟩
  change mass inst.val D < 1
  linarith only [he,low j hj,(valNN inst).mono hd',mass_erase inst.val hj,mass_erase inst.val hi]

theorem Residual.extend (r : Residual Z q S) (hs : 1 ≤ mass inst.val S)
    {T : Finset I} (ht : T ⊆ S) (h : mass inst.val T < 1)
    (top : ∀ y ∈ T, ∀ z ∈ S \ T, inst.val z ≤ inst.val y) :
    ∃ v ∈ Z.A.V, v.player = q ∧ T ⊆ v.items ∧ ∃ i ∉ T, Prefix S v i := by
  have hn : (S \ T).Nonempty := sdiff_nonempty.mpr
    (fun hh => h.not_ge (hs.trans ((valNN inst).mono hh)))
  obtain ⟨i,hi,hmax⟩ := exists_max_image _ inst.val hn
  obtain ⟨hi',hiT⟩ := mem_sdiff.mp hi
  have hsub : insert i T ⊆ S := insert_subset hi' ht
  have low : ∀ j ∈ insert i T, inst.val i ≤ inst.val j := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact le_rfl
    exact top _ hj _ hi
  have high (j) (hj : j ∈ S) (hj' : j ∉ insert i T) :=
    hmax j (mem_sdiff.mpr ⟨hj,fun h' => hj' (mem_insert_of_mem h')⟩)
  by_cases he : 1 ≤ mass inst.val (insert i T)
  · have hm := prefix_minimal (hsub.trans r.wants) (mem_insert_self i T) he
      (by rwa [erase_insert hiT]) low
    obtain ⟨v,hv,hp,hv'⟩ := r.vertex hsub hm
    refine ⟨v,hv,hp,hv'.symm ▸ subset_insert _ _,i,hiT,?_⟩
    exact ⟨hv'.symm ▸ hsub,by rw [hv']; simp,by rw [hv']; exact low,by rw [hv']; exact high⟩
  have top' : ∀ y ∈ insert i T, ∀ z ∈ S \ insert i T, inst.val z ≤ inst.val y := by
    intro y hy z hz
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    exact (high _ hz hz').trans (low _ hy)
  obtain ⟨v,hv,hp,ht',j,hj,hv'⟩ := r.extend hs hsub (lt_of_not_ge he) top'
  exact ⟨v,hv,hp,(subset_insert _ _).trans ht',j,fun h => hj (mem_insert_of_mem h),hv'⟩
termination_by (S \ T).card
decreasing_by
  exact card_lt_card ⟨sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _),
    fun hh => (mem_sdiff.mp (hh hi)).2 (mem_insert_self _ _)⟩

structure Largest (inst : Instance P I) (S : Finset I) (a : I) : Prop where
  mem : a ∈ S
  le : ∀ i ∈ S, inst.val i ≤ inst.val a

theorem largest (inst : Instance P I) (hs : S.Nonempty) : ∃ a, Largest inst S a := by
  obtain ⟨a,ha,h⟩ := exists_max_image _ inst.val hs
  exact ⟨a,ha,h⟩
theorem Largest.sub (h : Largest inst S a) (ht : T ⊆ S) (ha : a ∈ T) : Largest inst T a :=
  ⟨ha,fun _ hi => h.le _ (ht hi)⟩

theorem Residual.prefix (r : Residual Z q S) (hs : 1 ≤ mass inst.val S)
    (ha : Largest inst S a) :
    ∃ v ∈ Z.A.V, v.player = q ∧ a ∈ v.items ∧ ∃ i, i ≠ a ∧ Prefix S v i := by
  obtain ⟨v,hv,hp,ht,i,hi,h⟩ := r.extend hs (singleton_subset_iff.mpr ha.mem)
    (by rw [mass_single]; exact r.thin _ ha.mem) (by
      intro y hy z hz
      rw [mem_singleton.mp hy]
      exact ha.le _ (mem_sdiff.mp hz).1)
  exact ⟨v,hv,hp,singleton_subset_iff.mp ht,i,by simpa using hi,h⟩

def partners (inst : Instance P I) (S : Finset I) (a : I) :=
  (S.erase a).filter fun b => 1 ≤ inst.val a + inst.val b

theorem partner : b ∈ partners inst S a ↔ b ≠ a ∧ b ∈ S ∧ 1 ≤ inst.val a + inst.val b := by
  simp [partners,and_assoc]

theorem base_max (ha : Largest inst S a) : Largest inst (S \ partners inst S a) a :=
  ha.sub sdiff_subset (mem_sdiff.mpr ⟨ha.mem,by simp [partner]⟩)

theorem base_small (hi : i ∈ S \ partners inst S a) (hn : i ≠ a) :
    inst.val a + inst.val i < 1 :=
  lt_of_not_ge fun h => (mem_sdiff.mp hi).2 (partner.mpr ⟨hn,(mem_sdiff.mp hi).1,h⟩)

theorem Residual.base (r : Residual Z q S) (ha : Largest inst S a)
    (hs : 1 ≤ mass inst.val (S \ partners inst S a)) :
    ∃ v ∈ Z.A.V, v.player = q ∧ a ∈ v.items ∧ 3 ≤ v.items.card ∧
      ∃ i, i ≠ a ∧ inst.val a + inst.val i < 1 ∧ Prefix (S \ partners inst S a) v i := by
  obtain ⟨v,hv,hp,hva,i,hi,h⟩ := (r.sub sdiff_subset).prefix hs (base_max ha)
  refine ⟨v,hv,hp,hva,?_,i,hi,base_small (h.sub h.last) hi,h⟩
  have hc := (Z.ready.thin _ hv).card
  by_contra! hh
  obtain ⟨j,t⟩ := pair_of_two (by omega) hva
  exact (base_small (h.sub t.right) t.ne.symm).not_ge t.ge

theorem insert_family (r : Residual Z q S) (ha : a ∈ S) (hk : K ⊆ S) (t : Family Z.A q K)
    (h : ∀ i ∈ K, 1 ≤ inst.val a + inst.val i) : Family Z.A q (insert a K) := by
  apply r.family (insert_subset ha hk)
  intro i hi j hj hn
  rcases mem_insert.mp hi with rfl|hi' <;> rcases mem_insert.mp hj with rfl|hj'
  · contradiction
  · exact h _ hj'
  · rw [add_comm]; exact h _ hi'
  exact t.ge hi' hj' hn

theorem triangle (r : Residual Z q S) (ha : a ∈ S) (hb : b ∈ partners inst S a)
    (hc : c ∈ partners inst S a) (hn : b ≠ c) (h : 1 ≤ inst.val b + inst.val c) :
    ({a,b,c} : Finset I) ⊆ S ∧ ({a,b,c} : Finset I).card = 3 ∧ Family Z.A q {a,b,c} := by
  obtain ⟨hb',hb,hb''⟩ := partner.mp hb
  obtain ⟨hc',hc,hc''⟩ := partner.mp hc
  have hs := insert_subset hb (singleton_subset_iff.mpr hc)
  refine ⟨insert_subset ha hs,by simp [hb'.symm,hc'.symm,hn],?_⟩
  apply insert_family r ha hs
  · apply insert_family r hb (singleton_subset_iff.mpr hc)
    · intro i hi j hj hn
      exact (hn ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim
    · simpa
  · simp [hb'',hc'']

structure TopThree (inst : Instance P I) (S : Finset I) (a b c : I) : Prop where
  first : Largest inst S a
  second : Largest inst (partners inst S a) b
  third : Largest inst ((partners inst S a).erase b) c
  pair : 1 ≤ inst.val b + inst.val c

theorem top_three (ha : Largest inst S a) (t : HasFamily A q S 3) :
    ∃ b c, TopThree inst S a b c := by
  obtain ⟨K,hs,hk,ht⟩ := t
  have hh : K.erase a ⊆ partners inst S a := by
    intro i hi
    obtain ⟨hn,hi⟩ := mem_erase.mp hi
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (K.erase i).card by
      rw [card_erase_of_mem hi,hk]; decide)
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact partner.mpr ⟨hn,hs hi,(ht.ge hj hi hne).trans (add_le_add (ha.le _ (hs hj)) le_rfl)⟩
  have h2 : 1 < (K.erase a).card := by
    have := pred_card_le_card_erase (a := a) (s := K)
    omega
  obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp h2
  obtain ⟨b,hb⟩ := largest inst (show (partners inst S a).Nonempty from ⟨i,hh hi⟩)
  have h' : 1 < (partners inst S a).card := h2.trans_le (card_le_card hh)
  obtain ⟨c,hc⟩ := largest inst (card_pos.mp (show 0 < ((partners inst S a).erase b).card by
    rw [card_erase_of_mem hb.mem]; omega))
  have he := ht.ge (mem_erase.mp hi).2 (mem_erase.mp hj).2 hn
  refine ⟨b,c,ha,hb,hc,?_⟩
  by_cases h : j = b
  · subst j
    linarith only [he,hc.le i (mem_erase.mpr ⟨hn,hh hi⟩)]
  exact he.trans (add_le_add (hb.le _ (hh hi)) (hc.le _ (mem_erase.mpr ⟨h,hh hj⟩)))

namespace TopThree
variable (t : TopThree inst S a b c)
include t
theorem hb : b ∈ partners inst S a := t.second.mem
theorem hc : c ∈ partners inst S a := (mem_erase.mp t.third.mem).2
theorem cb : c ≠ b := (mem_erase.mp t.third.mem).1
theorem ba : b ≠ a := (partner.mp t.hb).1
theorem ca : c ≠ a := (partner.mp t.hc).1
theorem half : 1 / 2 ≤ inst.val a := by
  linarith only [t.first.le b (partner.mp t.hb).2.1, (partner.mp t.hb).2.2]
theorem tri (r : Residual Z q S) : Family Z.A q {a,b,c} :=
  (triangle r t.first.mem t.hb t.hc t.cb.symm t.pair).2.2
theorem small (r : Residual Z q S) (h4 : ¬HasFamily Z.A q S 4)
    (hj : j ∈ (partners inst S a).erase b) (hn : j ≠ c) : inst.val c + inst.val j < 1 := by
  by_contra! h
  obtain ⟨hjb,hj⟩ := mem_erase.mp hj
  obtain ⟨hja,hj,haj⟩ := partner.mp hj
  have hbc := t.second.le _ t.hc
  obtain ⟨hs,hk,ht⟩ := triangle r t.first.mem t.hb t.hc t.cb.symm t.pair
  apply h4
  refine ⟨insert j {a,b,c},insert_subset hj hs,?_,insert_family r hj hs ht ?_⟩
  · rw [card_insert_of_notMem (by simp [hja,hjb,hn]),hk]
  · simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl) <;> linarith
end TopThree

/-- Charge each discarded item once and the corresponding private parts separately. -/
theorem family_cost (r : Rates inst φ) (t : Family Z.A q K) (hx : x ∈ K)
    (hk : 2 ≤ K.card) :
    ∃ w, Neighbors Z.A (K.erase x) w ∧
      13 * ((K.card - 1 : ℕ) : ℝ) < φ x + mass (fun i => mass φ (w i)) (K.erase x) ∧
      13 * ((K.card - 1 : ℕ) : ℝ) <
        mass φ K + mass (fun i => mass φ ((w i).erase i)) (K.erase x) := by
  obtain ⟨B,w,_,hw,k⟩ := Z.family_last r t hx
  have h := (Z.over r.nn k (by omega)).trans_le ((r.nn.insert _ _).trans
    (add_le_add le_rfl (r.nn.bi _ _)))
  refine ⟨w,hw,h,?_⟩
  have he : mass (fun i => mass φ (w i)) (K.erase x) =
      mass (fun i => mass φ ((w i).erase i)) (K.erase x) + mass φ (K.erase x) := by
    unfold mass
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    obtain ⟨v,_,hh,hv⟩ := hw i hi
    simp only [hh]
    exact (mass_erase φ hv).symm
  change _ < φ x + mass (fun i => mass φ (w i)) (K.erase x) at h
  linarith only [h,he,mass_erase φ hx]

theorem Family.least (t : Family A q K) (hk : K.Nonempty) :
    ∃ x ∈ K, ∀ i ∈ K.erase x, 1 / 2 ≤ inst.val i := by
  obtain ⟨x,hx,h⟩ := exists_min_image _ inst.val hk
  refine ⟨x,hx,fun i hi => ?_⟩
  obtain ⟨hn,hi⟩ := mem_erase.mp hi
  linarith only [h _ hi,t.ge hi hx hn]

omit [Fintype I] in
theorem mass_except {ψ : I → ℝ} {r s : ℝ} (hi : i ∈ D) (hd : D.card = n + 1)
    (h : ψ i ≤ s) (hh : ∀ j ∈ D, j ≠ i → ψ j ≤ r) : mass ψ D ≤ s + n * r := by
  have he := mass_const (A := D.erase i) (f := ψ) (r := r)
    (fun j hj => hh j (mem_erase.mp hj).2 (mem_erase.mp hj).1)
  rw [card_erase_of_mem hi,hd,Nat.add_sub_cancel] at he
  linarith only [h,he,mass_erase ψ hi]

omit [Fintype I] in
private theorem three_sum {ψ : I → ℝ} {r s : ℝ} (hd : D.card = 3)
    (h : ∀ i ∈ D, ψ i ≤ s) (hi : i ∈ D) (hj : j ∈ D) (hn : j ≠ i)
    (h1 : ψ i ≤ r) (h2 : ψ j ≤ r) : mass ψ D ≤ 2 * r + s := by
  have he := mass_except (mem_erase.mpr ⟨hn,hj⟩)
    (show (D.erase i).card = 1 + 1 by rw [card_erase_of_mem hi,hd]) h2
    (fun _ hh _ => h _ (mem_erase.mp hh).2)
  norm_num at he
  linarith only [h1,he,mass_erase ψ hi]

omit [Fintype I] in
theorem mass_partial {ψ : I → ℝ} {r : ℝ} (ht : T ⊆ K) (hc : K.card = T.card + 1)
    (h : ∀ i ∈ K, ψ i ≤ r) : mass ψ K ≤ mass ψ T + r := by
  have hh := mass_const (A := K \ T) (f := ψ) (r := r) (fun _ hi => h _ (mem_sdiff.mp hi).1)
  rw [card_sdiff_of_subset ht,hc,Nat.add_sub_cancel_left,Nat.cast_one,one_mul] at hh
  linarith only [hh,mass_diff ψ ht]

theorem first_four {Z : StoppedState inst Q (g p inst)} (t : Family Z.A q K)
    (hk : K.card = 4) (ht : T ⊆ K) (hc : T.card = 3) : 13 / 6 < mass inst.val T := by
  obtain ⟨x,hx,hx'⟩ := t.least (card_pos.mp (by omega))
  obtain ⟨w,hw,hh,hv⟩ := family_cost (gRates p inst) t hx (by omega)
  rw [hk] at hh hv
  norm_num at hh hv
  let D := K.erase x
  have hd : D.card = 3 := by unfold D; rw [card_erase_of_mem hx,hk]
  let F := fun i => mass (g p inst) (w i)
  let E := fun i => mass (g p inst) ((w i).erase i)
  have hf (i) (hi : i ∈ D) : F i ≤ 2 * p.H := by
    obtain ⟨v,_,he,_⟩ := hw _ hi
    unfold F
    rw [he]
    exact v.g_bound p
  have he (i) (hi : i ∈ D) : E i ≤ 13 / 2 := by
    obtain ⟨v,_,he,hi'⟩ := hw _ hi
    unfold E
    rw [he]
    exact g_private_half p hi' (hx' _ hi)
  have heavy (i) (hi : i ∈ D) (h : p.H < E i) : F i ≤ 39 / 4 := by
    obtain ⟨v,_,he,hi'⟩ := hw _ hi
    unfold E at h
    unfold F
    rw [he] at h ⊢
    apply v.M_bound
    by_contra! hn
    have hc' : ((v.items.erase i).card : ℝ) ≤ 1 := by
      rw [card_erase_of_mem hi']
      exact_mod_cast (show v.items.card - 1 ≤ 1 by omega)
    have hle := mul_le_mul_of_nonneg_right hc' (show 0 ≤ p.H by linarith [p.H_bounds.1])
    linarith only [h,hle,gCap p inst (v.items.erase i)]
  have bound : mass E D ≤ 13 / 2 + 2 * p.H := by
    by_cases h : ∃ i ∈ D, p.H < E i
    · obtain ⟨i,hi,hi'⟩ := h
      have h' : ∀ j ∈ D, j ≠ i → E j ≤ p.H := by
        intro j hj hn
        by_contra! hj'
        have hm := three_sum hd hf hi hj hn (heavy i hi hi') (heavy j hj hj')
        change 39 < g p inst x + mass F D at hh
        have hcap : g p inst x ≤ p.H := g_H p _
        linarith only [hm,hh,hcap,p.H_bounds.2]
      have h'' := mass_except hi (show D.card = 2 + 1 from hd) (he i hi) h'
      norm_num at h''
      exact h''
    push Not at h
    have hm := mass_const h
    rw [hd] at hm
    norm_num at hm
    linarith only [hm,p.H_bounds.2]
  have ht' := mass_partial (ψ := g p inst) ht (by omega) (fun _ _ => g_H p _)
  have hg := gAffine p inst T
  rw [hc] at hg
  norm_num at hg
  change 39 < mass (g p inst) K + mass E D at hv
  linarith only [hv,ht',bound,hg,p.H_bounds.2,p.δ_bounds.2]

theorem middle_triangle {Z : StoppedState inst Q (l p inst)} (t : Family Z.A q K)
    (hk : K.card = 3) (ht : T ⊆ K) (hc : T.card = 2) :
    26 < p.L * (mass inst.val T + 3) + 7 * p.h ∧ 13 < p.H + 6 * mass inst.val T := by
  obtain ⟨x,hx,hx'⟩ := t.least (card_pos.mp (by omega))
  obtain ⟨w,hw,_,hv⟩ := family_cost (lHalf p inst).rates t hx (by omega)
  rw [hk] at hv
  norm_num at hv
  have he (i) (hi : i ∈ K.erase x) :
      mass (l p inst) ((w i).erase i) ≤ p.L + 2 * p.h := by
    obtain ⟨v,_,he,hi'⟩ := hw _ hi
    rw [he]
    by_cases h : 3 ≤ (v.items.erase i).card
    · have ht' := v.private_le_size hi' (by decide : 2 ≤ 3) h
      norm_num at ht'
      unfold PriceParams.L
      linarith only [ht',hx' i hi,(lHalf p inst).bound (v.items.erase i),p.h_pos]
    have ha := mass_affine (f := l p inst) (A := v.items.erase i)
      (g := inst.val) (r := p.L) (t := p.h) (fun _ _ => min_le_right _ _)
    have hr : ((v.items.erase i).card : ℝ) ≤ 2 := by exact_mod_cast (by omega :
      (v.items.erase i).card ≤ 2)
    unfold PriceParams.L at *
    linarith only [ha,v.drop hi',mul_le_mul_of_nonneg_right hr p.h_pos.le]
  have hh := mass_const he
  rw [card_erase_of_mem hx,hk] at hh
  norm_num at hh
  have hg := mass_affine (f := l p inst) (A := T) (g := inst.val)
    (r := p.L) (t := p.h) (fun _ _ => min_le_right _ _)
  rw [hc] at hg
  norm_num at hg
  have hthin := t.thin (by omega)
  have hu := mass_partial (ψ := l p inst) (r := p.L + p.h) ht (by omega)
    (fun i hi => (min_le_right _ _).trans (by
      unfold PriceParams.L
      linarith only [hthin i hi]))
  have h : 26 < p.L * (mass inst.val T + 3) + 7 * p.h := by linarith only [hv,hh,hg,hu]
  refine ⟨h,?_⟩
  unfold PriceParams.L PriceParams.h at h
  unfold PriceParams.H
  linarith only [p.upper,h]

section HalfStop

theorem union_add (hi : i ∈ v.items) (hw : i ∈ w.items) :
    mass inst.val (v.items ∪ w.items) < mass inst.val v.items + 1 :=
  ((valNN inst).extra hi hw).trans_lt (add_lt_add_right (w.drop hw) _)

theorem union_value (hi : i ∈ v.items) (hw : i ∈ w.items) (hj : j ∈ v.items ∪ w.items) :
    mass inst.val (v.items ∪ w.items) < 2 + inst.val j := by
  rcases mem_union.mp hj with h|h
  · linarith only [union_add hi hw,v.lt_add h]
  rw [union_comm]
  linarith only [union_add hw hi,w.lt_add h]

theorem union_two (h : 2 ≤ (v.items ∩ w.items).card) :
    mass inst.val (v.items ∪ w.items) < 2 := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp h
  obtain ⟨hi,hi'⟩ := mem_inter.mp hi
  obtain ⟨hj,hj'⟩ := mem_inter.mp hj
  have hs : v.items ∪ w.items ⊆ v.items.erase i ∪ w.items.erase j := by
    intro x hx
    rcases mem_union.mp hx with hv|hw
    · by_cases h : x = i
      · subst x; exact mem_union_right _ (mem_erase.mpr ⟨hij,hi'⟩)
      exact mem_union_left _ (mem_erase.mpr ⟨h,hv⟩)
    by_cases h : x = j
    · subst x; exact mem_union_left _ (mem_erase.mpr ⟨hij.symm,hj⟩)
    exact mem_union_right _ (mem_erase.mpr ⟨h,hw⟩)
  linarith only [(valNN inst).mono hs,(valNN inst).union (v.items.erase i) (w.items.erase j),
    v.drop hi,w.drop hj']

namespace Half
variable (h : Half inst φ)
include h

theorem over (k : Batch Z.A B n S) (hn : 0 < n) :
    2 * (n : ℝ) < mass inst.val S := by
  linarith only [Z.over h.nn k hn,h.bound S]

theorem one (k : Batch Z.A B 1 S) : 2 < mass inst.val S := by
  linarith only [Z.one h.nn k,h.bound S]

theorem two (k : Batch Z.A B 2 S) : 4 < mass inst.val S := by
  linarith only [Z.two h.nn k,h.bound S]

theorem single (e : Z.A.Adj v w) : (v.items ∩ w.items).card = 1 := by
  obtain ⟨B,k⟩ := Z.blast e
  obtain ⟨i,hi,hw⟩ := e.meet
  have hp := card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,hw⟩⟩
  by_contra hn
  exact (h.one k.batch).asymm (union_two (by omega))

theorem unique (e : Z.A.Adj v w) (hi : i ∈ v.items) (hw : i ∈ w.items)
    (hj : j ∈ v.items) (hj' : j ∈ w.items) : i = j :=
  card_le_one.mp (h.single e).le i (mem_inter.mpr ⟨hi,hw⟩) j (mem_inter.mpr ⟨hj,hj'⟩)

theorem avoids (hv : v ∈ Z.A.V) : Disjoint v.items Z.W := by
  apply disjoint_left.mpr
  intro i hi hz
  obtain ⟨w,e⟩ := incident hv
  obtain ⟨B,k⟩ := Z.blast e
  obtain ⟨j,hj,hw⟩ := e.meet
  have hx := mem_union_left w.items hi
  have hs : (v.items ∪ w.items) \ Z.W ⊆ (v.items ∪ w.items).erase i := by
    intro a ha
    obtain ⟨ha,hb⟩ := mem_sdiff.mp ha
    exact mem_erase.mpr ⟨fun e => hb (e.symm ▸ hz),ha⟩
  have he := (Z.expensive h.nn k.batch (by decide)).trans_le (h.nn.mono hs)
  norm_num at he
  linarith only [he,h.bound ((v.items ∪ w.items).erase i),mass_erase inst.val hx,
    union_value hj hw hx]

theorem through (hv : v ∈ Z.A.V) (hi : i ∈ v.items) :
    ∃ w, Z.A.Adj v w ∧ i ∈ w.items := by
  by_contra! hn
  obtain ⟨w,e⟩ := incident hv
  obtain ⟨B,k⟩ := Z.blast e
  have he (u) (hu : Z.A.Adj v u) : ∃ j ∈ v.items.erase i, j ∈ u.items := by
    obtain ⟨j,hj,hj'⟩ := hu.meet
    exact ⟨j,mem_erase.mpr ⟨fun h => hn u hu (h ▸ hj'),hj⟩,hj'⟩
  have hc : Batch Z.A B 1 (v.items.erase i ∪ w.items) := by
    apply k.cover subset_union_right
    intro u hu
    obtain ⟨j,hj,hj'⟩ := he u hu
    exact ⟨j,hj',mem_union_left _ hj⟩
  obtain ⟨j,hj,hj'⟩ := he w e
  linarith only [h.one hc,(valNN inst).extra hj hj',v.drop hi,w.drop hj']

/-- A survivor must contribute more than 1 minus any item of the exploded union. -/
theorem survivor_cost (e : Shot Z.A B v w) (hu : u ∈ B.V) (hi : i ∈ v.items ∪ w.items) :
    1 < inst.val i + mass inst.val (u.items \ (v.items ∪ w.items)) := by
  obtain ⟨C,z,k⟩ := force hu
  obtain ⟨j,hj,hj'⟩ := e.adj.meet
  obtain ⟨a,ha,hz⟩ := k.adj.meet
  have hb := h.two (e.batch.trans k.batch)
  let U := v.items ∪ w.items
  rw [← union_assoc] at hb
  have hm := (valNN inst).extra (mem_union_right U ha) hz
  have hs : U ∪ u.items ⊆ U ∪ (u.items \ U) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact mem_union_left _ h
    exact mem_union.mpr (or_iff_not_imp_left.mpr fun hn => mem_sdiff.mpr ⟨h,hn⟩)
  linarith only [hb,hm,(valNN inst).mono hs,(valNN inst).union U (u.items \ U),
    union_value hj hj' hi,z.drop hz]

theorem survives (e : Shot Z.A B v w) (hu : u ∈ B.V) :
    (u.items ∩ (v.items ∪ w.items)).card ≤ 1 := by
  by_contra! hn
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hn
  obtain ⟨hi,hi'⟩ := mem_inter.mp hi
  obtain ⟨hj,hj'⟩ := mem_inter.mp hj
  have hs : u.items \ (v.items ∪ w.items) ⊆ (u.items.erase j).erase i := by
    intro a ha
    obtain ⟨ha,hb⟩ := mem_sdiff.mp ha
    exact mem_erase.mpr ⟨fun e => hb (e.symm ▸ hi'),
      mem_erase.mpr ⟨fun e => hb (e.symm ▸ hj'),ha⟩⟩
  linarith only [h.survivor_cost e hu hi',(valNN inst).mono hs,
    mass_erase inst.val (mem_erase.mpr ⟨hij,hi⟩),u.drop hj]

theorem same_player (e : Z.A.Adj v w) (hu : u ∈ Z.A.V) (hp : u.player = v.player) :
    (u.items ∩ w.items).card ≤ 1 := by
  obtain ⟨B,k⟩ := Z.blast e
  by_cases hn : u = v
  · subst u; exact (h.single e).le
  by_cases ha : Z.A.Adj w u
  · exact (h.single ha.symm).le
  exact (card_le_card (inter_subset_inter Subset.rfl subset_union_right)).trans
    (h.survives k.shot (k.shot.same hu hn hp ha))

theorem inter (r : Residual Z q S) (e : Z.A.Adj v w) (hp : v.player = q) :
    mass inst.val (S ∩ w.items) < 1 := by
  by_contra! hn
  have he := w.eq_of_ge inter_subset_right hn
  have hs : w.items ⊆ S := he.le.trans inter_subset_left
  obtain ⟨u,hu,hq,hu'⟩ := r.copy hs
  have hh := h.same_player e hu (hq.trans hp.symm)
  rw [hu',inter_self] at hh
  have := (Z.ready.thin w e.right).card
  omega

theorem partner_forced (e : Z.A.Adj v w) (hu : u ∈ Z.A.V)
    (hp : u.player = v.player) (t : Pair u a c) (ha : a ∈ v.items) (hw : a ∉ w.items)
    (hi : i ∈ v.items) (hc : inst.val i + inst.val c ≤ 1) : c ∈ w.items := by
  by_contra hn
  obtain ⟨B,k⟩ := Z.blast e
  have hb := k.shot.keep hu hp (by
    intro j hj
    rcases t.mem.mp hj with rfl|rfl
    · exact hw
    · exact hn)
  have hs : u.items \ (v.items ∪ w.items) ⊆ {c} := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    exact mem_singleton.mpr ((t.mem.mp hj).resolve_left fun h => hj' (mem_union_left _ (h.symm ▸ ha)))
  have hm := (valNN inst).mono hs
  rw [mass_single] at hm
  linarith only [hc,hm,h.survivor_cost k.shot hb (mem_union_left w.items hi)]

theorem pair_forced (e : Z.A.Adj v w) (tv : Pair v a b) (hb : b ∈ w.items)
    (hu : u ∈ Z.A.V) (hp : u.player = v.player) (tu : Pair u a c)
    (hc : inst.val b + inst.val c < 1) : c ∈ w.items :=
  h.partner_forced e hu hp tu tv.left (Z.pair_one h.rates (.refl _) tv e hb) tv.right hc.le

theorem outside (r : Residual Z q S) (e : Z.A.Adj v w) (hp : v.player = q)
    (t : Prefix S v i) (hi : i ∈ w.items) (hc : 3 ≤ v.items.card) :
    mass inst.val (S \ w.items) < 1 := by
  by_contra! hn
  have ht : v.items.erase i ⊆ S \ w.items := by
    intro j hj
    obtain ⟨hj',hj⟩ := mem_erase.mp hj
    exact mem_sdiff.mpr ⟨t.sub hj,fun hw => hj' (h.unique e hj hw t.last hi)⟩
  have top : ∀ y ∈ v.items.erase i, ∀ z ∈ (S \ w.items) \ v.items.erase i,
      inst.val z ≤ inst.val y := by
    intro y hy z hz
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    obtain ⟨hz,hw⟩ := mem_sdiff.mp hz
    have hnv : z ∉ v.items := fun h => hz' (mem_erase.mpr ⟨fun e => hw (e.symm ▸ hi),h⟩)
    exact (t.later _ hz hnv).trans (t.least _ (mem_erase.mp hy).2)
  obtain ⟨u,hu,hq,hs,j,_,tu⟩ := (r.sub sdiff_subset).extend hn ht (v.drop t.last) top
  obtain ⟨B,k⟩ := Z.blast e
  have hb := k.shot.keep hu (hq.trans hp.symm) (fun _ hj => (mem_sdiff.mp (tu.sub hj)).2)
  have hs' : v.items.erase i ⊆ u.items ∩ (v.items ∪ w.items) :=
    fun _ hx => mem_inter.mpr ⟨hs hx,mem_union_left _ (mem_erase.mp hx).2⟩
  have := (card_le_card hs').trans (h.survives k.shot hb)
  rw [card_erase_of_mem t.last] at this
  omega

private theorem base_cover (r : Residual Z q S) (ha : Largest inst S a)
    (hs : 1 ≤ mass inst.val (S \ partners inst S a)) :
    ∃ w : Bundle inst 1, partners inst S a ⊆ w.items ∧ mass inst.val (S ∩ w.items) < 1 ∧
      mass inst.val (S \ w.items) < 1 := by
  obtain ⟨v,hv,hp,hva,hc,i,hai,hi,t⟩ := r.base ha hs
  obtain ⟨w,e,hw⟩ := h.through hv t.last
  have hn : a ≠ i := hai.symm
  have hna : a ∉ w.items := fun h' => hn (h.unique e hva h' t.last hw)
  have hh : partners inst S a ⊆ w.items := by
    intro j hj
    obtain ⟨hne,hj,hj'⟩ := partner.mp hj
    obtain ⟨u,hu,hq,tu⟩ := r.pair ha.mem hj hne.symm hj'
    exact h.partner_forced e hu (hq.trans hp.symm) tu hva hna t.last
      (by linarith only [hi,ha.le _ hj])
  refine ⟨w,hh,h.inter r e hp,?_⟩
  apply lt_of_le_of_lt _ (h.outside (r.sub sdiff_subset) e hp t hw hc)
  apply (valNN inst).mono
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hj,fun h => hj' (hh h)⟩,hj'⟩


theorem partners_small (r : Residual Z q S) (ha : a ∈ S) (ht : T ⊆ partners inst S a)
    (hb : b ∈ T) (hs : ∀ j ∈ T, j ≠ b → inst.val b + inst.val j < 1) :
    mass inst.val T < 1 := by
  obtain ⟨hne,hb',hv⟩ := partner.mp (ht hb)
  obtain ⟨v,hv,hp,tv⟩ := r.pair ha hb' hne.symm hv
  obtain ⟨w,e,hw,_⟩ := Z.through h.rates hv tv
  apply lt_of_le_of_lt _ (h.inter r e hp)
  apply (valNN inst).mono
  intro j hj
  obtain ⟨hn,hj',hj''⟩ := partner.mp (ht hj)
  refine mem_inter.mpr ⟨hj',?_⟩
  by_cases h' : j = b
  · exact h'.symm ▸ hw
  obtain ⟨u,hu,hq,tu⟩ := r.pair ha hj' hn.symm hj''
  exact h.pair_forced e tv hw hu (hq.trans hp.symm) tu (hs _ hj h')

theorem triangle_free (r : Residual Z q S) (ht : ¬HasFamily Z.A q S 3) :
    mass inst.val S < 2 := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · norm_num
  obtain ⟨a,ha⟩ := largest inst hs
  by_cases h1 : 1 ≤ mass inst.val (S \ partners inst S a)
  · obtain ⟨w,_,hw,hw'⟩ := h.base_cover r ha h1
    linarith only [hw,hw',mass_split inst.val S w.items]
  have hp : mass inst.val (partners inst S a) < 1 := by
    rcases (partners inst S a).eq_empty_or_nonempty with he|⟨b,hb⟩
    · rw [he]; norm_num
    apply h.partners_small r ha.mem Subset.rfl hb
    intro j hj hn
    exact lt_of_not_ge fun h' => ht ⟨_,triangle r ha.mem hb hj hn.symm h'⟩
  have hs' : partners inst S a ⊆ S := fun _ hi => (partner.mp hi).2.1
  linarith only [h1,hp,mass_diff inst.val hs']

theorem triangle_parts (r : Residual Z q S) (t : TopThree inst S a b c)
    (h4 : ¬HasFamily Z.A q S 4) :
    mass inst.val (S \ partners inst S a) < 1 ∧
      mass inst.val ((partners inst S a).erase b) < 1 := by
  refine ⟨?_,h.partners_small r t.first.mem (erase_subset _ _) t.third.mem
    (fun _ hj hn => t.small r h4 hj hn)⟩
  by_contra! h1
  obtain ⟨w,hw,hw',_⟩ := h.base_cover r t.first h1
  have sub : ({b,c} : Finset I) ⊆ S ∩ w.items := insert_subset
    (mem_inter.mpr ⟨(partner.mp t.hb).2.1,hw t.hb⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨(partner.mp t.hc).2.1,hw t.hc⟩))
  have hm := (valNN inst).mono sub
  rw [mass_pair _ t.cb.symm] at hm
  exact hw'.not_ge (t.pair.trans hm)
end Half
end HalfStop

theorem mass_f (p : PriceParams) (inst : Instance P I) (S : Finset I) :
    mass (f p inst) S = 6 * mass inst.val S := by simp [mass,f,fPrice,mul_sum]

namespace Terminal
variable {Z : StoppedState inst Q (f p inst)}

theorem over (k : Batch Z.A A n S) (hn : 0 < n) : 13 * (n : ℝ) < 6 * mass inst.val S := by
  rw [← mass_f p inst]
  exact Z.over (fHalf p inst).nn k hn

theorem two (k : Batch Z.A A 2 S) : 13 / 3 < mass inst.val S := by
  have h := Z.two (fHalf p inst).nn k
  rw [mass_f] at h
  linarith

theorem value (hv : v ∈ Z.A.V) : 7 / 6 < mass inst.val v.items := by
  obtain ⟨w,e⟩ := incident hv
  obtain ⟨A,k⟩ := Z.blast e
  obtain ⟨i,hi,hw⟩ := e.meet
  have h := Z.one (fHalf p inst).nn k.batch
  rw [mass_f] at h
  linarith only [h,union_add hi hw]

theorem item (hv : v ∈ Z.A.V) (hi : i ∈ v.items) : 1 / 6 < inst.val i := by
  linarith only [value hv,v.lt_add hi]

theorem size (hv : v ∈ Z.A.V) : v.items.card ≤ 6 := by
  by_contra! hn
  have h := v.value_le_size (by decide : 2 ≤ 7) hn
  norm_num at h
  linarith only [value hv,h]

private theorem upper_of {d : ℝ} (hc : 3 ≤ v.items.card) (hi : i ∈ v.items)
    (hl : ∀ x ∈ v.items, d < inst.val x) :
    inst.val i < 1 - ((v.items.card : ℝ) - 2) * d := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (v.items.erase i).card by rw [card_erase_of_mem hi]; omega)
  obtain ⟨hn,hj⟩ := mem_erase.mp hj
  have hi'' := mem_erase.mpr ⟨hn.symm,hi⟩
  have hb : ∀ x ∈ (v.items.erase j).erase i, d ≤ inst.val x :=
    fun _ hx => (hl _ (mem_erase.mp (mem_erase.mp hx).2).2).le
  have h : (((v.items.erase j).erase i).card : ℝ) * d ≤
      mass inst.val ((v.items.erase j).erase i) := by simpa [mass] using sum_le_sum hb
  rw [card_erase_of_mem hi'',card_erase_of_mem hj,Nat.cast_sub (by omega),
    Nat.cast_sub (by omega),Nat.cast_one] at h
  linarith only [h,mass_erase inst.val hi'',v.drop hj]

theorem upper (hv : v ∈ Z.A.V) (hc : 3 ≤ v.items.card) (hi : i ∈ v.items) :
    inst.val i < 1 - ((v.items.card : ℝ) - 2) * (1 / 6) :=
  upper_of hc hi (fun _ hx => item hv hx)

theorem triangle_sum (t : Family Z.A q K) (hk : K.card = 3)
    (ht : T ⊆ K) (hc : T.card = 2) : 4 / 3 < mass inst.val T := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < K.card by omega)
  obtain ⟨w,hw,_,hh⟩ := family_cost (fHalf p inst).rates t hx (by omega)
  have h (i) (hi : i ∈ K.erase x) : mass (f p inst) ((w i).erase i) ≤ 6 := by
    obtain ⟨v,_,he,hi'⟩ := hw i hi
    rw [he,mass_f]
    linarith only [v.drop hi']
  have he := mass_const h
  rw [card_erase_of_mem hx,hk] at he
  rw [hk,mass_f] at hh
  norm_num at he hh
  linarith only [he,hh,mass_partial ht (by omega)
    (fun i hi => (t.thin (by omega) i hi).le)]

theorem triangle_item (t : Family Z.A q K) (hk : K.card = 3) (hi : i ∈ K) :
    1 / 3 < inst.val i := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (K.erase i).card by rw [card_erase_of_mem hi,hk]; decide)
  obtain ⟨hn,hj⟩ := mem_erase.mp hj
  have h := triangle_sum t hk (insert_subset hi (singleton_subset_iff.mpr hj)) (card_pair hn.symm)
  rw [mass_pair _ hn.symm] at h
  linarith only [h,t.thin (by omega) j hj]

/-- Prescribe the first edge, then force on the remaining two items. -/
theorem neighbor (t : Family Z.A q K) (hk : K.card = 3) (hp : v.player = q)
    (hs : v.items ⊆ K) (hc : v.items.card = 2) (e : Z.A.Adj v w) (hi : i ∈ w.items) :
    1 / 3 < inst.val i := by
  obtain ⟨j,hj,hw⟩ := e.meet
  obtain ⟨a,tv⟩ := pair_of_two hc hj
  obtain ⟨B,k⟩ := Z.blast e
  have t' := Z.discard (fHalf p inst).rates (.refl _) t hp (hs tv.right)
    (hs hj) tv.symm k.shot hw
  have h2 : (K.erase j).card = 2 := by rw [card_erase_of_mem (hs hj),hk]
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((K.erase j).erase a).card by
    rw [card_erase_of_mem (mem_erase.mpr ⟨tv.ne.symm,hs tv.right⟩),h2]; decide)
  obtain ⟨hn,hb⟩ := mem_erase.mp hb
  obtain ⟨u,hu,_,tu⟩ := t' b hb a (mem_erase.mpr ⟨tv.ne.symm,hs tv.right⟩) hn
  obtain ⟨C,z,ez⟩ := force hu
  have he := two (k.batch.trans ez.batch)
  have he' := (valNN inst).shared (mem_union_left w.items tv.right)
    (mem_union_left z.items tu.right)
  obtain ⟨d,hd,hz⟩ := ez.adj.meet
  have he'' := union_add hd hz
  rw [tu.sum] at he''
  have h1 := (valNN inst).shared hj hw
  rw [tv.sum] at h1
  linarith only [he,he',he'',h1,w.lt_add hi,t.thin (by omega) _ (hs tv.right),
    t.thin (by omega) _ (mem_erase.mp hb).2]

theorem larger (t : Family Z.A q K) (hk : K.card = 3) (hv : v ∈ Z.A.V)
    (hc : 3 ≤ v.items.card) (hx : x ∈ v.items) (hx' : x ∈ K) :
    v.items.card = 3 ∧ ∀ i ∈ v.items, 1 / 3 < inst.val i ∧ inst.val i < 2 / 3 := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (K.erase x).card by rw [card_erase_of_mem hx',hk]; decide)
  obtain ⟨hn,ha⟩ := mem_erase.mp ha
  obtain ⟨u,hu,hq,tu⟩ := t _ hx' _ ha hn.symm
  have hs : u.items ⊆ K := by rw [tu.eq]; exact insert_subset hx' (singleton_subset_iff.mpr ha)
  have hl (i) (hi : i ∈ v.items) : 1 / 3 < inst.val i := by
    by_contra! h
    obtain ⟨w,e,hw⟩ := (fHalf p inst).through hv hi
    obtain ⟨B,k⟩ := Z.blast e
    have he (z : Bundle inst 1) (hz : i ∈ z.items) : u ≠ z ∧ ¬Z.A.Adj z u := by
      constructor
      · rintro rfl
        exact h.not_gt (triangle_item t hk (hs hz))
      exact fun h' => h.not_gt (neighbor t hk hq hs tu.card h'.symm hz)
    have hb := k.shot.survive hu (he v hi).1 (he w hw).1 (he v hi).2 (he w hw).2
    obtain ⟨C,z,ez⟩ := force hb
    obtain ⟨d,hd,hz⟩ := ez.adj.meet
    have he' := union_add hd hz
    rw [tu.sum] at he'
    linarith only [h,two (k.batch.trans ez.batch),union_value hi hw (mem_union_left _ hi),
      (valNN inst).shared (mem_union_left w.items hx) (mem_union_left z.items tu.left),
      he',t.thin (by omega) _ ha]
  have h3 : v.items.card = 3 := by
    by_contra hn
    have h4 := upper_of (show 3 ≤ v.items.card from hc) hx hl
    have h4' : (4 : ℝ) ≤ v.items.card := by exact_mod_cast (show 4 ≤ v.items.card by omega)
    linarith only [h4,h4',hl _ hx]
  refine ⟨h3,fun i hi => ⟨hl _ hi,?_⟩⟩
  have hh := upper_of hc hi hl
  rw [h3] at hh
  norm_num at hh
  exact hh
end Terminal

/-- The four terminal conclusions, in the coordinates of the current graph. -/
structure TerminalValues (A : State inst) : Prop where
  thin : ∀ v ∈ A.V, Thin inst v.items
  vertex : ∀ v ∈ A.V, 7 / 6 < mass inst.val v.items ∧ v.items.card ≤ 6 ∧
    ∀ i ∈ v.items, 1 / 6 < inst.val i ∧ (3 ≤ v.items.card →
      inst.val i < 1 - ((v.items.card : ℝ) - 2) * (1 / 6))
  triangle : ∀ q K, Family A q K → K.card = 3 →
    (∀ T ⊆ K, T.card = 2 → 4 / 3 < mass inst.val T) ∧ ∀ i ∈ K, 1 / 3 < inst.val i
  neighbor : ∀ q K, Family A q K → K.card = 3 → ∀ v w : Bundle inst 1,
    v.player = q → v.items ⊆ K → v.items.card = 2 → A.Adj v w → ∀ i ∈ w.items, 1 / 3 < inst.val i
  larger : ∀ q K, Family A q K → K.card = 3 → ∀ v ∈ A.V, 3 ≤ v.items.card →
    ∀ x ∈ v.items, x ∈ K → v.items.card = 3 ∧
      ∀ i ∈ v.items, 1 / 3 < inst.val i ∧ inst.val i < 2 / 3

theorem terminal_values (Z : StoppedState inst Q (f p inst)) (h : State.Sub Z.A A) :
    TerminalValues A := by
  refine ⟨fun v hv => Z.ready.thin v (h.verts hv),fun v hv => ?_,fun q K t hk => ?_,
    fun q K t hk v w hp hs hc e i hi => ?_,
    fun q K t hk v hv hc x hx hx' => ?_⟩
  · have hv' := h.verts hv
    exact ⟨Terminal.value hv',Terminal.size hv',fun _ hi =>
      ⟨Terminal.item hv' hi,fun hc => Terminal.upper hv' hc hi⟩⟩
  · exact ⟨fun _ ht hc => Terminal.triangle_sum (t.up h) hk ht hc,
      fun _ hi => Terminal.triangle_item (t.up h) hk hi⟩
  · exact Terminal.neighbor (t.up h) hk hp hs hc (h.adj e) hi
  · exact Terminal.larger (t.up h) hk (h.verts hv) hc hx hx'

/-! The first-stop triangle bound splits according to whether a and its
nonpartners reach one. In the second case the full coupled price bound is needed. -/
namespace First
variable {Z : StoppedState inst Q (g p inst)}

private theorem cap (p : PriceParams) (inst : Instance P I) (x : I) :
    g p inst x ≤ p.H := g_H p _
private theorem affine (p : PriceParams) (inst : Instance P I) (x : I) :
    g p inst x ≤ 6 * inst.val x + p.δ := g_δ p _
private theorem mono (p : PriceParams) (h : inst.val x ≤ inst.val y) :
    g p inst x ≤ g p inst y := gPrice_mono p h

private theorem pair_cost (p : PriceParams) (hi : i ∈ w.items) (hc : w.items.card = 2) :
    mass (g p inst) w.items ≤ g p inst i + p.H := by
  obtain ⟨j,t⟩ := pair_of_two hc hi
  rw [t.sum]
  exact add_le_add le_rfl (cap _ _ _)

private theorem small_cost (p : PriceParams) (hi : i ∈ w.items) (hx : inst.val i ≤ 1 / 2) :
    mass (g p inst) w.items ≤ 39 / 4 := by
  by_cases hc : 3 ≤ w.items.card
  · exact w.M_bound p hc
  have ht : (w.items.erase i).card ≤ 1 := by rw [card_erase_of_mem hi]; omega
  have h' := mul_le_mul_of_nonneg_right (show ((w.items.erase i).card : ℝ) ≤ 1 by
    exact_mod_cast ht) (show 0 ≤ p.H by linarith [p.H_bounds.1])
  linarith only [h',gCap p inst (w.items.erase i),mass_erase (g p inst) hi,
    affine p inst i,hx,p.δ_bounds.2,p.H_bounds.2]

private theorem inter (r : Residual Z q S) (e : Shot Z.A A v w) (hp : v.player = q)
    (h : mass (g p inst) (v.items ∪ w.items) ≤ 18) : mass inst.val (S ∩ w.items) < 1 := by
  by_contra! hn
  have he := w.eq_of_ge inter_subset_right hn
  obtain ⟨u,hu,hq,hu'⟩ := r.copy (w := w) (he.le.trans inter_subset_left)
  have hv := e.same hu (fun h => Z.unequal (gRates p inst) e.adj
    (by rw [← h,hu'])) (hq.trans hp.symm)
    (fun h => Z.unequal (gRates p inst) h hu'.symm)
  obtain ⟨B,z,k⟩ := force hv
  obtain ⟨i,hi,hz⟩ := k.adj.meet
  have hm := Z.two (gNN p inst) (e.batch.trans k.batch)
  rw [hu',← union_assoc,union_assoc v.items w.items w.items,union_idempotent] at hm
  have hi' : i ∈ w.items := hu' ▸ hi
  linarith only [hm,h,(gNN p inst).extra (mem_union_right v.items hi') hz,
    g_private p hz,p.s_lt]

private theorem keep (e : Shot A B v w) (hv : v.player = q) (h : Family A q K)
    (hk : K ⊆ S \ w.items) : Family B q K :=
  h.keep e hv Subset.rfl (fun _ hi => (mem_sdiff.mp (hk hi)).2)

/-- Bound the three explosions in Case 1a, including the repeated largest item. -/
private theorem peak (p : PriceParams) (ha : a ∈ v.items) (hc : 3 ≤ v.items.card) :
    mass (g p inst) v.items + p.s + 2 * max (39 / 4) (g p inst a + p.H) ≤ 39 := by
  rcases le_total (g p inst a + p.H) (39 / 4) with h|h
  · rw [max_eq_left h]
    linarith only [v.M_bound p hc,p.s_lt]
  rw [max_eq_right h]
  have hp := v.private_le_size ha (by decide : 2 ≤ 2) (by rw [card_erase_of_mem ha]; omega)
  norm_num at hp
  have hm : 3 * g p inst a + 16 * (1 - inst.val a) + 2 * p.H + p.s ≤ 39 := by
    have h1 := cap p inst a
    have h2 := affine p inst a
    unfold PriceParams.δ PriceParams.H at *
    linarith only [h1,h2,p.lower,p.s_bounds.2]
  linarith only [hm,hp,mass_erase (g p inst) ha,gEight p inst (v.items.erase a)]

private theorem no_triangle (r : Residual Z q S) (e : Shot Z.A A v w) (hp : v.player = q)
    (ha : Largest inst (S \ w.items) a) (hv : a ∈ v.items) (hc : 3 ≤ v.items.card) :
    ¬HasFamily Z.A q (S \ w.items) 3 := by
  intro t
  obtain ⟨b,c,ht⟩ := top_three ha t
  obtain ⟨hs,hk,tk⟩ := triangle (r.sub sdiff_subset) ha.mem ht.hb ht.hc ht.cb.symm ht.pair
  let K : Finset I := {a,b,c}
  have hka : a ∈ K := mem_insert_self _ _
  obtain ⟨B,x,z,hx,hz,k⟩ := Z.family_any (gRates p inst) e.batch.run.sub
    (keep e hp tk hs) ⟨a,hka⟩
  rw [hk] at k
  have hm := Z.three (gNN p inst) (e.batch.trans k)
  have hax : g p inst x ≤ g p inst a := mono p (ha.le _ (hs hx))
  let D := K.erase x
  have he (i) (hi : i ∈ D) :
      mass (g p inst) (z i) ≤ max (39 / 4) (g p inst a + p.H) := by
    obtain ⟨u,hu,hu',hi'⟩ := hz _ hi
    rw [hu']
    by_cases h : 3 ≤ u.items.card
    · exact (u.M_bound p h).trans (le_max_left _ _)
    have h2 := (Z.ready.thin u hu).card
    exact ((pair_cost p hi' (by omega)).trans (add_le_add
      (mono p (ha.le i (hs (mem_erase.mp hi).2))) le_rfl)).trans (le_max_right _ _)
  have hd : D.card = 2 := by unfold D K; rw [card_erase_of_mem hx,hk]
  have hsum := ((gNN p inst).bi D z).trans (mass_const he)
  rw [hd,Nat.cast_ofNat] at hsum
  have hmem : a ∈ insert x (D.biUnion z) := by
    by_cases h : a = x
    · exact mem_insert.mpr (.inl h)
    have hi := mem_erase.mpr ⟨h,hka⟩
    obtain ⟨u,_,hu,ha'⟩ := hz _ hi
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨a,hi,hu.symm ▸ ha'⟩)
  have hh := (gNN p inst).shared (mem_union_left w.items hv) hmem
  change 39 < mass (g p inst) ((v.items ∪ w.items) ∪ insert x (D.biUnion z)) at hm
  linarith only [hm,hh,(gNN p inst).insert x (D.biUnion z),hsum,hax,
    g_add p e.adj,peak p hv hc]

private theorem second_small (r : Residual Z q D) (ha : Largest inst D a)
    (hx : Largest inst (partners inst D a) x) (ht : ¬HasFamily Z.A q D 3)
    (hy : y ∈ D) (hya : y ≠ a) (hyx : y ≠ x) : inst.val y ≤ 1 / 2 := by
  by_contra! h
  have hp : y ∈ partners inst D a := partner.mpr ⟨hya,hy,by linarith only [h,ha.le _ hy]⟩
  exact ht ⟨_,triangle r ha.mem hx.mem hp hyx.symm (by linarith only [h,hx.le _ hp])⟩

private theorem small_pair (p : PriceParams) (t : Pair u a j)
    (ha : 1 / 2 ≤ inst.val a) (hj : inst.val j ≤ 1 / 2) (e : B.Adj u z) :
    mass (g p inst) (u.items ∪ z.items) ≤ 65 / 4 := by
  rcases t.side e with h|h
  · have hh := (gNN p inst).extra t.left h
    rw [t.sum] at hh
    linarith only [hh,cap p inst a,affine p inst j,hj,p.δ_bounds.2,p.H_bounds.2,
      g_private_half p h ha]
  rw [t.union h]
  linarith only [small_cost p h hj,(gNN p inst).insert a z.items,cap p inst a,p.H_bounds.2]

/-- In Case 1b the second explosion must take an outside pair. -/
private theorem escape (r : Residual Z q D) (ha : Largest inst D a)
    (hx : Largest inst (partners inst D a) x) (ht : ¬HasFamily Z.A q D 3)
    (h : 1 / 2 ≤ inst.val a) (k : Batch Z.A A 1 S) (hs : a ∈ S)
    (hg : mass (g p inst) S ≤ 65 / 4) (hu : u ∈ A.V) (tu : Pair u a x) :
    ∃ B z y, Shot A B u z ∧ Pair z x y ∧ y ∉ D := by
  obtain ⟨B,z,e,hz⟩ := Z.direction (gRates p inst) k.run.sub hu tu
  rcases hz with ⟨hz,hn⟩ | ⟨hz,_,om⟩
  · have hm := Z.two (gNN p inst) (k.trans e.batch)
    have hcost : 39 / 4 < mass (g p inst) z.items := by
      have hh := (gNN p inst).shared hs (mem_union_left z.items tu.left)
      rw [tu.union hz] at hm hh
      linarith only [hg,hm,hh,(gNN p inst).insert a z.items]
    have hc := (Z.ready.thin z (k.run.sub.verts e.adj.right)).card
    have h3 : ¬3 ≤ z.items.card := fun hc => hcost.not_ge (z.M_bound p hc)
    obtain ⟨y,ty⟩ := pair_of_two (by omega) hz
    refine ⟨B,z,y,e,ty,fun hy => ?_⟩
    have hya : y ≠ a := fun he => hn (he ▸ ty.right)
    exact hcost.not_ge (small_cost p ty.right (second_small r ha hx ht hy hya ty.ne.symm))
  linarith only [Z.two (gNN p inst) (k.trans om),hg,(gNN p inst).extra hs hz,
    g_private_half p hz h]

private theorem no_outside (r : Residual Z q S) (e : Shot Z.A A v w) (hp : v.player = q)
    (ha : Largest inst (S \ w.items) a) (hx : Largest inst (partners inst (S \ w.items) a) x)
    (ht : ¬HasFamily Z.A q (S \ w.items) 3) (h : 1 / 2 ≤ inst.val a) (hv : a ∈ v.items)
    (hg : mass (g p inst) (v.items ∪ w.items) ≤ 65 / 4) (hd : 2 < mass inst.val (S \ w.items)) :
    False := by
  let D := S \ w.items
  have rd : Residual Z q D := r.sub sdiff_subset
  obtain ⟨hxa,hx',hx''⟩ := partner.mp hx.mem
  obtain ⟨u,hu,hq,tu⟩ := rd.pair ha.mem hx' hxa.symm hx''
  have hsub : u.items ⊆ D := by rw [tu.eq]; exact insert_subset ha.mem (singleton_subset_iff.mpr hx')
  have hu' := e.keep hu (hq.trans hp.symm) (fun _ hi => (mem_sdiff.mp (hsub hi)).2)
  obtain ⟨B,z,y,k,tz,hy⟩ := escape rd ha hx ht h e.batch (mem_union_left _ hv) hg hu' tu
  have ha' := ha.sub (erase_subset x _) (mem_erase.mpr ⟨hxa.symm,ha.mem⟩)
  have h1 : 1 ≤ mass inst.val (D.erase x) := by
    linarith only [hd,mass_erase inst.val hx',rd.thin x hx']
  obtain ⟨v',hv',hp',ha'',_,_,pr⟩ := (rd.sub (erase_subset x _)).prefix h1 ha'
  have hvA := e.keep hv' (hp'.trans hp.symm) (fun _ hi =>
    (mem_sdiff.mp (mem_erase.mp (pr.sub hi)).2).2)
  have hvB := k.keep hvA (hp'.trans hq.symm) (by
    intro i hi hi'
    obtain ⟨hn,hi⟩ := mem_erase.mp (pr.sub hi)
    exact hy (((tz.mem.mp hi').resolve_left hn) ▸ hi))
  obtain ⟨C,w',k'⟩ := force hvB
  have hc := (Z.ready.thin v' hv').card
  have h3 : mass (g p inst) (v'.items ∪ w'.items) ≤ 65 / 4 := by
    by_cases h3 : 3 ≤ v'.items.card
    · obtain ⟨j,hj,hw'⟩ := k'.adj.meet
      exact U_bound p h3 ha'' h hj hw'
    obtain ⟨j,tj⟩ := pair_of_two (by omega) ha''
    obtain ⟨hn,hj⟩ := mem_erase.mp (pr.sub tj.right)
    exact small_pair p tj h (second_small rd ha hx ht hj tj.ne.symm hn) k'.adj
  have hm := Z.three (gNN p inst) ((e.batch.trans k.batch).trans k'.batch)
  have hs := mem_union_left w.items hv
  have hh := (gNN p inst).shared hs (mem_union_left z.items tu.left)
  have hh' := (gNN p inst).shared (mem_union_left (u.items ∪ z.items) hs)
    (mem_union_left w'.items ha'')
  rw [tu.union tz.left] at hm hh hh'
  linarith only [hm,hg,h3,hh,hh',(gNN p inst).insert a z.items,pair_cost p tz.left tz.card,
    mono p (ha.le x hx'),p.H_bounds.2]

private theorem large_base (r : Residual Z q S) (t : TopThree inst S a b c)
    (hs : 3 ≤ mass inst.val S) (h : 1 ≤ mass inst.val (S \ partners inst S a)) : False := by
  obtain ⟨v,hv,hp,hva,hc,_⟩ := r.base t.first h
  obtain ⟨w,ev,ha⟩ := Z.miss (gRates p inst) hv a
  obtain ⟨A,k⟩ := Z.blast ev
  obtain ⟨i,hi,hw⟩ := ev.meet
  have hg := U_bound p hc hva t.half hi hw
  have hm := inter r k.shot hp (by linarith only [hg])
  have hd : 2 < mass inst.val (S \ w.items) := by
    linarith only [hs,hm,mass_split inst.val S w.items]
  have ha' := t.first.sub sdiff_subset (mem_sdiff.mpr ⟨t.first.mem,ha⟩)
  have hn : (partners inst (S \ w.items) a).Nonempty := by
    have aux (j) (hj : j ∈ partners inst S a) (h : j ∉ w.items) :
        (partners inst (S \ w.items) a).Nonempty := by
      obtain ⟨hn,hj,h⟩ := partner.mp hj
      exact ⟨j,partner.mpr ⟨hn,mem_sdiff.mpr ⟨hj,by assumption⟩,h⟩⟩
    by_cases hb : b ∈ w.items
    · apply aux c t.hc
      intro hc
      have hsub : ({b,c} : Finset I) ⊆ S ∩ w.items := insert_subset
        (mem_inter.mpr ⟨(partner.mp t.hb).2.1,hb⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(partner.mp t.hc).2.1,hc⟩))
      have hh := (valNN inst).mono hsub
      rw [mass_pair _ t.cb.symm] at hh
      exact hm.not_ge (t.pair.trans hh)
    exact aux b t.hb hb
  obtain ⟨x,hx⟩ := largest inst hn
  exact no_outside r k.shot hp ha' hx (no_triangle r k.shot hp ha' hva hc) t.half hva hg hd

/-- The exact envelope at j = 1/8. Equality still buys three explosions. -/
theorem sharp_three (p : PriceParams) (hj : j ∈ w.items) (hc : inst.val c + inst.val j < 1) :
    4 * p.H + g p inst c + mass (g p inst) w.items ≤ 39 := by
  have he := mass_erase (g p inst) hj
  have hc' := affine p inst c
  by_cases hn : 8 ≤ (w.items.erase j).card
  · have hs : g p inst j ≤ p.s * inst.val j := g_s p _
    have h : (p.s - 6) * inst.val j + mass (g p inst) (w.items.erase j) ≤
        (p.s - 6) / 8 + p.s := by
      rcases le_total (inst.val j) (1/8) with h|h
      · have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ p.s - 6 by linarith [p.s_bounds.1])
        linarith only [ht,g_private p hj]
      have ht := w.private_le_size hj (by decide : 2 ≤ 8) hn
      norm_num at ht
      have hs' : 0 ≤ p.s := by linarith [p.s_bounds.1]
      linarith only [gSlope p inst (w.items.erase j),mul_le_mul_of_nonneg_left ht.le hs',
        mul_le_mul_of_nonneg_left h hs',h]
    linarith only [h,hc',hc,he,hs,p.peak]
  have hn' : ((w.items.erase j).card : ℝ) ≤ 7 := by exact_mod_cast (by omega :
    (w.items.erase j).card ≤ 7)
  have ht := mul_le_mul_of_nonneg_right hn' p.δ_bounds.1.le
  have h : 4 * p.H + 12 + 9 * p.δ ≤ 39 := by
    unfold PriceParams.H PriceParams.δ
    linarith only [p.lower]
  linarith only [h,hc',hc,he,affine p inst j,ht,gAffine p inst (w.items.erase j),w.drop hj]

private theorem missed (r : Residual Z q S) (t : TopThree inst S a b c)
    (h4 : ¬HasFamily Z.A q S 4) (e : Shot Z.A A v w) (hp : v.player = q)
    (tv : Pair v a c) (hw : c ∈ w.items) (hE : 1 ≤ mass inst.val ((partners inst S a).erase b)) :
    ∃ j ∈ (partners inst S a).erase b, j ∉ w.items := by
  by_contra! hn
  have he : w.items = (partners inst S a).erase b := w.eq_of_ge (fun _ hi => hn _ hi) hE
  have hsub : w.items ⊆ S := by
    rw [he]
    exact fun _ hi => (partner.mp (mem_erase.mp hi).2).2.1
  have hc := (Z.ready.thin w e.adj.right).card
  have h3 : 3 ≤ w.items.card := by
    by_contra! h
    obtain ⟨j,tj⟩ := pair_of_two (by omega) hw
    exact (t.small r h4 (he ▸ tj.right) tj.ne.symm).not_ge tj.ge
  have hg : mass (g p inst) (v.items ∪ w.items) ≤ 18 := by
    rw [tv.union hw]
    linarith only [(gNN p inst).insert a w.items,cap p inst a,w.M_bound p h3,p.H_bounds.2]
  have hh := inter r e hp hg
  rw [inter_eq_right.mpr hsub] at hh
  exact hh.not_ge w.one

private theorem two_cost (e : Shot Z.A A v w) (tv : Pair v a c) (hw : c ∈ w.items)
    (k : Shot A B u z) (tu : Pair u a j) (hz : j ∈ z.items) :
    26 < g p inst a + mass (g p inst) w.items + mass (g p inst) z.items := by
  have h := Z.two (gNN p inst) (e.batch.trans k.batch)
  rw [tv.union hw,tu.union hz,insert_union,union_insert,insert_idem] at h
  linarith only [h,(gNN p inst).insert a (w.items ∪ z.items),(gNN p inst).union w.items z.items]

private theorem misses_b (r : Residual Z q S) (t : TopThree inst S a b c)
    (e : Shot Z.A A v w) (tv : Pair v a c) (hw : c ∈ w.items)
    (k : Shot A B u z) (tu : Pair u a j) (hp : u.player = q)
    (hj : j ∈ (partners inst S a).erase b) (hz : j ∈ z.items) : b ∉ z.items := by
  intro hb
  have h2 := (Z.ready.thin _ (e.batch.run.sub.verts k.adj.right)).card
  have h3 : 3 ≤ z.items.card := by
    by_contra! h
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    have hbj : 1 ≤ inst.val b + inst.val j := by
      have he := eq_of_subset_of_card_le (insert_subset hb (singleton_subset_iff.mpr hz))
        (by rw [card_pair hn.symm]; omega)
      exact (show Pair z b j from ⟨hn.symm,he.symm⟩).ge
    have tri := (triangle r t.first.mem t.hb hj hn.symm hbj).2.2
    have hsub : u.items ⊆ ({a,b,j} : Finset I) := by
      rw [tu.eq]
      exact insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (by simp))
    exact Z.restriction (gRates p inst) (.refl _) tri hp hsub
      (e.batch.run.sub.adj k.adj) tu.right hz tu.card b (by simp) hn.symm hb
  have hm := two_cost e tv hw k tu hz
  by_cases h : 3 ≤ w.items.card
  · linarith only [hm,w.M_bound p h,z.M_bound p h3,cap p inst a,p.H_bounds.2]
  have hc := (Z.ready.thin _ e.adj.right).card
  have hu := pair_cost p hw (by omega)
  linarith only [hm,hu,cap p inst a,affine p inst c,affine p inst b,
    g_private_large p hb h3,mass_erase (g p inst) hb,t.second.le _ t.hc,p.H_bounds.2,p.δ_bounds.2]

private theorem third_cost (p : PriceParams) (t : Pair u a b) (hab : inst.val b ≤ inst.val a)
    (e : B.Adj u z) :
    mass (g p inst) (u.items ∪ z.items) ≤ g p inst a + 2 * p.H := by
  rcases t.side e with h|h
  · rw [t.symm.union h]
    exact ((gNN p inst).insert _ _).trans (add_le_add (mono p hab) (z.g_bound p))
  rw [t.union h]
  exact ((gNN p inst).insert _ _).trans (add_le_add le_rfl (z.g_bound p))

private theorem finish_three (r : Residual Z q S) (t : TopThree inst S a b c)
    (e : Shot Z.A A v w) (hp : v.player = q) (tv : Pair v a c)
    (hw : c ∈ w.items) (ha : a ∉ w.items) (hb : b ∉ w.items)
    (k : Shot A B u z) (hq : u.player = q) (tu : Pair u a j)
    (hz : j ∈ z.items) (hna : a ∉ z.items) (hnb : b ∉ z.items)
    (hc : inst.val c + inst.val j < 1) (hj : inst.val j ≤ inst.val c) : False := by
  obtain ⟨_,hb',h1⟩ := partner.mp t.hb
  obtain ⟨u',hu',hp',tu'⟩ := r.pair t.first.mem hb' t.ba.symm h1
  have huA := e.keep hu' (hp'.trans hp.symm) (by
    intro i hi
    rcases tu'.mem.mp hi with rfl|rfl
    · exact ha
    · exact hb)
  have huB := k.keep huA (hp'.trans hq.symm) (by
    intro i hi
    rcases tu'.mem.mp hi with rfl|rfl
    · exact hna
    · exact hnb)
  obtain ⟨C,z',k'⟩ := force huB
  have hm := Z.three (gNN p inst) ((e.batch.trans k.batch).trans k'.batch)
  have hs := (gNN p inst).shared (mem_union_left (u.items ∪ z.items)
    (mem_union_left w.items tv.left)) (mem_union_left z'.items tu'.left)
  rw [tv.union hw,tu.union hz,insert_union,union_insert,insert_idem] at hm hs
  have hg : 39 < 3 * p.H + mass (g p inst) w.items + mass (g p inst) z.items := by
    linarith only [hm,hs,third_cost p tu' (t.first.le _ hb') k'.adj,
      (gNN p inst).insert a (w.items ∪ z.items),(gNN p inst).union w.items z.items,cap p inst a]
  by_cases h : 3 ≤ w.items.card
  · have h' : inst.val j ≤ 1 / 2 := by linarith only [hj,hc]
    linarith only [hg,w.M_bound p h,small_cost p hz h',p.H_bounds.2]
  have h2 := (Z.ready.thin _ e.adj.right).card
  linarith only [hg,pair_cost p hw (by omega),sharp_three p hz hc]

private theorem small_base (r : Residual Z q S) (t : TopThree inst S a b c)
    (h4 : ¬HasFamily Z.A q S 4) (hs : 3 ≤ mass inst.val S)
    (h : mass inst.val (S \ partners inst S a) < 1) : False := by
  have hE : 1 ≤ mass inst.val ((partners inst S a).erase b) := by
    have hsub : partners inst S a ⊆ S := fun _ hi => (partner.mp hi).2.1
    linarith only [hs,h,mass_diff inst.val hsub,mass_erase inst.val t.hb,
      r.thin _ (partner.mp t.hb).2.1]
  obtain ⟨v,hv,hp,tv⟩ := r.pair t.first.mem (partner.mp t.hc).2.1
    t.ca.symm (partner.mp t.hc).2.2
  obtain ⟨w,ev,hw,ha⟩ := Z.through (gRates p inst) hv tv
  obtain ⟨A,e⟩ := Z.blast ev
  have hb : b ∉ w.items := by
    have hsub : v.items ⊆ ({a,b,c} : Finset I) := by
      rw [tv.eq]
      exact insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (by simp))
    exact Z.restriction (gRates p inst) (.refl _) (t.tri r) hp hsub ev tv.right hw tv.card
      b (by simp) t.cb.symm
  obtain ⟨j,hj,hjw⟩ := missed r t h4 e.shot hp tv hw hE
  have hcj := t.small r h4 hj (fun he => hjw (he.symm ▸ hw))
  obtain ⟨hn,hj',haj⟩ := partner.mp (mem_erase.mp hj).2
  obtain ⟨u,hu,hq,tu⟩ := r.pair t.first.mem hj' hn.symm haj
  have hu' := e.shot.keep hu (hq.trans hp.symm) (by
    intro i hi
    rcases tu.mem.mp hi with rfl|rfl
    · exact ha
    · exact hjw)
  have h0 := e.batch
  rw [tv.union hw] at h0
  have hbudget : mass (g p inst) w.items ≤ 13 * (1 : ℕ) := by
    norm_num
    exact (gRates p inst).bundle _ (Z.ready.thin _ ev.right)
  obtain ⟨B,z,k,hz,hna⟩ := Z.prescribe (gRates p inst) h0 hbudget hu' tu
  have hnb := misses_b r t e.shot tv hw k tu hq hj hz
  exact finish_three r t e.shot hp tv hw ha hb k hq tu hz hna hnb hcj (t.third.le _ hj)

end First

theorem first_triangle {Z : StoppedState inst Q (g p inst)} (r : Residual Z q S)
    (t : HasFamily Z.A q S 3) (h4 : ¬HasFamily Z.A q S 4) : mass inst.val S < 3 := by
  by_contra! hs
  have hn : S.Nonempty := by
    by_contra! he
    rw [he,mass_empty] at hs
    norm_num at hs
  obtain ⟨a,ha⟩ := largest inst hn
  obtain ⟨b,c,ht⟩ := top_three ha t
  rcases lt_or_ge (mass inst.val (S \ partners inst S a)) 1 with h|h
  · exact First.small_base r ht h4 hs h
  exact First.large_base r ht hs h

end SantaClausGap
