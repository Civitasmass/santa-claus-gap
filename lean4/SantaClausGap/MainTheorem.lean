module

public import SantaClausGap.LocalPacking
public import SantaClausGap.PricingV3
public import SantaClausGap.Rank

/-! Configuration receipts, their aggregation, and the integrality gap. -/

@[expose] public section

noncomputable section
open Finset

namespace SantaClausGap
open State Column

variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
  {inst : Instance P I} {Q : Finset P} {A B : State inst} {q : P}
  {C S K : Finset I} {i j : I} {φ : I → ℝ}

private def emptyPacking (A : State inst) : Packing A :=
  ⟨0, fun _ => le_rfl, fun _ hd => (lt_irrefl (0 : ℝ) hd).elim,
    fun i => by simpa [load] using cap_nn A i⟩

theorem Packing.load_zero_of_support (pk : Packing A)
    (hs : ∀ d, 0 < pk.wt d → d.items ⊆ C) (hi : i ∉ C) : load pk.wt i = 0 := by
  rw [load, ← pk.sum_support]
  exact sum_eq_zero fun d hd => by
    rw [inc, ite_eq_right (fun h => hi (hs d (pk.pos hd) h)), zero_mul]

namespace V3

variable {ph : PhasesV3 Q A}

private structure Config (inst : Instance P I) (Q : Finset P) (q : P) (C : Finset I) : Prop where
  mem : q ∈ Q
  wants : C ⊆ inst.desires q
  thin : Thin inst C
  value : R ≤ mass inst.val C

private theorem Config.rest (c : Config inst Q q C) (Z : StoppedState inst Q φ) :
    Residual Z q (C \ Z.W) :=
  ⟨c.mem, sdiff_subset.trans c.wants, c.thin.sub sdiff_subset,
    disjoint_left.mpr fun _ hi => (mem_sdiff.mp hi).2⟩

private def Receipt (ph : PhasesV3 Q A) (C : Finset I) : Prop :=
  ∃ pk : Packing ph.stLast.A, (∀ d, 0 < pk.wt d → d.items ⊆ C \ ph.stLast.W) ∧
    13 ≤ mass ph.pricePaid (C ∩ ph.stLast.W) + 6 * pk.val

private theorem no_family {n : ℕ} {W U : Finset I} (h : ¬HasFamily A q (C \ W) n)
    (hs : State.Sub A B) (hw : W ⊆ U) : ¬HasFamily B q (C \ U) n := by
  rintro ⟨K, hk, hc, t⟩
  exact h ⟨K, hk.trans (sdiff_subset_sdiff_right _ hw), hc, t.up hs⟩

private theorem paid_single (ph : PhasesV3 Q A) (hi : i ∈ S) :
    ph.pricePaid i ≤ mass ph.pricePaid S := by
  simpa only [mass_single] using ph.pricePaid_nonneg.mono (singleton_subset_iff.mpr hi)

/-- Two items of a triangle can always be counted. We obtain their identities
along with a packing so that the same split also applies after a fourth item is paid. -/
private theorem triangle_receipt (r : Residual ph.stLast q (C \ ph.stLast.W))
    (hs : K ⊆ C) (hk : K.card = 3) (t : Family B q K) :
    ∃ pk : Packing ph.stLast.A, (∀ d, 0 < pk.wt d → d.items ⊆ C \ ph.stLast.W) ∧
      ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧
        6 * (inst.val x + inst.val y) ≤ mass ph.pricePaid (K ∩ ph.stLast.W) + 6 * pk.val := by
  by_cases h : ∃ x ∈ K, x ∈ ph.stLast.W
  · obtain ⟨x, hx, hw⟩ := h
    have hx' := mem_inter.mpr ⟨hx, hw⟩
    have hx6 := ph.pricePaid_ge_base x hw
    by_cases h' : ∃ y ∈ K.erase x, y ∈ ph.stLast.W
    · obtain ⟨y, hy, hyw⟩ := h'
      obtain ⟨hne, hy⟩ := mem_erase.mp hy
      have hb := paid_single ph (mem_erase.mpr ⟨hne, mem_inter.mpr ⟨hy, hyw⟩⟩)
      refine ⟨emptyPacking _, fun _ hd => (lt_irrefl (0 : ℝ) hd).elim,
        x, hx, y, hy, hne.symm, ?_⟩
      rw [show (emptyPacking ph.stLast.A).val = 0 by simp [emptyPacking, Packing.val, objective]]
      linarith only [hb, hx6, ph.pricePaid_ge_base y hyw, mass_erase ph.pricePaid hx']
    have hsub : K.erase x ⊆ C \ ph.stLast.W := fun a ha =>
      mem_sdiff.mpr ⟨hs (mem_of_mem_erase ha), fun h => h' ⟨a, ha, h⟩⟩
    have hc : (K.erase x).card = 2 := by rw [card_erase_of_mem hx, hk]
    obtain ⟨a, ha⟩ := largest inst (card_pos.mp (by omega : 0 < (K.erase x).card))
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < ((K.erase x).erase a).card by
      rw [card_erase_of_mem ha.mem, hc]; decide)
    obtain ⟨hne, hb⟩ := mem_erase.mp hb
    have hv := t.ge (mem_of_mem_erase ha.mem) (mem_of_mem_erase hb) hne.symm
    obtain ⟨pk, hp, hv⟩ := local_packing_pair r (hsub ha.mem) (hsub hb) hne.symm hv (ha.le b hb)
    refine ⟨pk, fun d hd => (hp d hd).trans
      (insert_subset (hsub ha.mem) (singleton_subset_iff.mpr (hsub hb))),
      x, hx, b, mem_of_mem_erase hb, (mem_erase.mp hb).1.symm, ?_⟩
    linarith only [hv, hx6, paid_single ph hx']
  have hsub : K ⊆ C \ ph.stLast.W := fun a ha =>
    mem_sdiff.mpr ⟨hs ha, fun hw => h ⟨a, ha, hw⟩⟩
  obtain ⟨a, ha⟩ := largest inst (card_pos.mp (by omega : 0 < K.card))
  obtain ⟨b, c, u⟩ := top_three ha (show HasFamily B q K 3 from ⟨K, Subset.rfl, hk, t⟩)
  obtain ⟨htri, _, ht⟩ := triangle (r.sub hsub) ha.mem u.hb u.hc u.cb.symm u.pair
  have hb := (partner.mp u.hb).2.1
  obtain ⟨pk, hp, hv⟩ := local_packing_triangle r ht (htri.trans hsub) rfl
    u.ba.symm u.ca.symm u.cb.symm (u.second.le _ u.hc) (ha.le _ hb)
  refine ⟨pk, fun d hd => (hp d hd).trans (htri.trans hsub),
    b, hb, c, (partner.mp u.hc).2.1, u.cb.symm, ?_⟩
  linarith only [hv, ph.pricePaid_nonneg.nonneg (K ∩ ph.stLast.W)]

private theorem paid_triangle (c : Config inst Q q C) (hi : i ∈ C ∩ ph.stLast.W)
    (hs : K ⊆ C) (hn : i ∉ K) (hk : K.card = 3) (t : Family B q K)
    (h : ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      13 ≤ ph.pricePaid i + 6 * (inst.val x + inst.val y)) : Receipt ph C := by
  obtain ⟨pk, hp, x, hx, y, hy, hne, hv⟩ := triangle_receipt (ph := ph) (c.rest _) hs hk t
  have hsub : K ∩ ph.stLast.W ⊆ (C ∩ ph.stLast.W).erase i :=
    subset_erase.mpr ⟨inter_subset_inter hs Subset.rfl, fun h => hn (mem_inter.mp h).1⟩
  refine ⟨pk, hp, ?_⟩
  linarith only [h x hx y hy hne, hv, ph.pricePaid_nonneg.mono hsub, mass_erase ph.pricePaid hi]

private theorem first_four_receipt (c : Config inst Q q C)
    (h4 : HasFamily ph.stG.A q (C \ ph.stG.W) 4) : Receipt ph C := by
  obtain ⟨K, hs, hk, t⟩ := h4
  have hC := hs.trans (sdiff_subset : C \ ph.stG.W ⊆ C)
  by_cases h : ∃ i ∈ K, i ∈ ph.stLast.W
  · obtain ⟨i, hi, hw⟩ := h
    have he : (K.erase i).card = 3 := by rw [card_erase_of_mem hi, hk]
    apply paid_triangle c (mem_inter.mpr ⟨hC hi, hw⟩) ((erase_subset i K).trans hC)
      (notMem_erase _ _) he (t.sub (erase_subset _ _))
    intro x hx y hy hn
    have hix := (mem_erase.mp hx).1.symm
    have hiy := (mem_erase.mp hy).1.symm
    have hsub := insert_subset hi (insert_subset (mem_of_mem_erase hx)
      (singleton_subset_iff.mpr (mem_of_mem_erase hy)))
    have hv := first_four (c.rest ph.stG) t hs hk hsub (by simp [hix, hiy, hn])
    simp only [mass, sum_insert (show i ∉ ({x,y} : Finset I) by simp [hix, hiy]),
      sum_insert (show x ∉ ({y} : Finset I) by simp [hn]), sum_singleton] at hv
    linarith only [hv, ph.pricePaid_ge_base i hw]
  have hsub : K ⊆ C \ ph.stLast.W := fun a ha =>
    mem_sdiff.mpr ⟨hC ha, fun hw => h ⟨a, ha, hw⟩⟩
  have r := c.rest ph.stLast
  obtain ⟨pk, hp, hv⟩ := local_packing_k4 r ⟨K, hsub, hk,
    r.family hsub fun _ hx _ hy hn => t.ge hx hy hn⟩
  exact ⟨pk, hp, by linarith only [hv, ph.pricePaid_nonneg.nonneg (C ∩ ph.stLast.W)]⟩

/-! Above the base rate of six, a short receipt bounds every subsum of excess.
The truncation at zero just extends the excess by zero outside the final cover. -/

private def bonus (ph : PhasesV3 Q A) (i : I) : ℝ :=
  max (ph.pricePaid i - 6 * inst.val i) 0

private theorem bonus_nn (ph : PhasesV3 Q A) : NN (bonus ph) :=
  fun _ => le_max_right _ _

private theorem bonus_eq (hi : i ∈ ph.stLast.W) :
    bonus ph i = ph.pricePaid i - 6 * inst.val i :=
  max_eq_left (sub_nonneg.mpr (ph.pricePaid_ge_base i hi))

private theorem bonus_le (ph : PhasesV3 Q A) (hi : i ∈ S) : bonus ph i ≤ mass (bonus ph) S :=
  single_le_sum (fun j _ => bonus_nn ph j) hi

omit [Fintype I] [DecidableEq I] in
private theorem lower_sum {r : ℝ} {f v : I → ℝ} (h : ∀ i ∈ S, r * v i ≤ f i) :
    r * mass v S ≤ mass f S := by
  unfold mass
  rw [mul_sum]
  exact sum_le_sum h

private def Short (ph : PhasesV3 Q A) (C : Finset I) : Prop :=
  mass (bonus ph) (C ∩ ph.stLast.W) < δ

private theorem base_packing (c : Config inst Q q C)
    (h4 : ¬HasFamily ph.stG.A q (C \ ph.stG.W) 4) :
    ∃ pk : Packing ph.stLast.A, (∀ d, 0 < pk.wt d → d.items ⊆ C \ ph.stLast.W) ∧
      mass inst.val (C \ ph.stLast.W) - 1 ≤ pk.val :=
  local_packing_no_k4 (c.rest ph.stLast) (no_family h4 ph.g_last_sub ph.g_last_cover)

private theorem short_of_failure (c : Config inst Q q C)
    (h4 : ¬HasFamily ph.stG.A q (C \ ph.stG.W) 4) (hf : ¬Receipt ph C) : Short ph C := by
  obtain ⟨pk, hp, hv⟩ := base_packing (ph := ph) c h4
  have he : mass (bonus ph) (C ∩ ph.stLast.W) =
      mass ph.pricePaid (C ∩ ph.stLast.W) - 6 * mass inst.val (C ∩ ph.stLast.W) := by
    unfold mass
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ hi => bonus_eq (mem_inter.mp hi).2
  unfold Short
  by_contra! hx
  apply hf
  refine ⟨pk, hp, ?_⟩
  linarith only [hx, he, hv, mass_split inst.val C ph.stLast.W, c.value, coupled.2.2.2.1]

private theorem Short.sub (h : Short ph C) (hs : S ⊆ ph.stLast.W) :
    mass (bonus ph) (C ∩ S) < δ :=
  ((bonus_nn ph).mono (inter_subset_inter Subset.rfl hs)).trans_lt h

private theorem Short.erase (h : Short ph C) (hi : i ∈ C ∩ ph.stG.W)
    {r : ℝ} (hb : δ - r ≤ bonus ph i) :
    mass (bonus ph) ((C ∩ ph.stLast.W).erase i) < r := by
  have hi' := inter_subset_inter Subset.rfl ph.g_last_cover hi
  unfold Short at h
  linarith only [h, hb, mass_erase (bonus ph) hi']

private theorem band_bonus (hi : i ∈ ph.stG.W) (hu : u₀ ≤ inst.val i ∧ inst.val i ≤ u₂) :
    δ - γ ≤ bonus ph i := by
  rw [bonus_eq (ph.g_last_cover hi), ph.pricePaid_at_g i hi]
  exact (gPrice_band hu).2

private theorem cap_bonus (hi : i ∈ ph.stG.W) (hc : g inst i = H) :
    δ - L ≤ bonus ph i := by
  rw [bonus_eq (ph.g_last_cover hi), ph.pricePaid_at_g i hi, hc]
  linarith only [ph.stG.ready.paid i hi, coupled.2.1]

private def Regular (ph : PhasesV3 Q A) (i : I) : Prop :=
  i ∈ ph.stG.W → ¬(u₀ ≤ inst.val i ∧ inst.val i ≤ u₂) ∧ g inst i < H

private theorem regular_of_small (h : bonus ph i < γ) : Regular ph i := by
  intro hi
  have hγ : γ < δ - L ∧ γ < δ - γ := by
    unfold γ
    constructor <;> linarith only [δ_bounds.1, L_bounds.2]
  refine ⟨fun hu => (h.trans hγ.2).not_ge (band_bonus hi hu), ?_⟩
  exact (g_H inst i).lt_of_ne (fun hc => (h.trans hγ.1).not_ge (cap_bonus hi hc))

private theorem untruncate {b x y : ℝ} (he : b / d * min x d ≤ y) (hy : y < b) :
    b / d * x ≤ y := by
  rcases le_total x d with hx | hx
  · rwa [min_eq_left hx] at he
  rw [min_eq_right hx, div_mul_cancel₀ _ d_pos.ne'] at he
  exact (hy.not_ge he).elim

private theorem first_slope (hr : Regular ph i) (hi : i ∈ ph.stG.W)
    (hb : bonus ph i < δ) : δ / d * inst.val i ≤ bonus ph i := by
  apply untruncate _ hb
  rw [bonus_eq (ph.g_last_cover hi), ph.pricePaid_at_g i hi]
  exact gPrice_excess (hr hi).1 (hr hi).2 (inst.val_nonneg i)

private theorem second_slope (hr : Regular ph i) (hi : i ∈ ph.stH.W)
    (hb : bonus ph i < L) : L / d * inst.val i ≤ bonus ph i := by
  by_cases hg : i ∈ ph.stG.W
  · have hle : L ≤ δ := by linarith only [L_bounds.2, δ_bounds.1]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle d_pos.le)
      (inst.val_nonneg i)).trans (first_slope hr hg (hb.trans_le hle))
  apply untruncate _ hb
  rw [bonus_eq (ph.h_last_cover hi), ph.pricePaid_at_h i (mem_sdiff.mpr ⟨hi, hg⟩)]
  exact hPrice_excess (inst.val_nonneg i)

private theorem half_slope (hr : Regular ph i) (hi : i ∈ (ph.stLin (idx0 inst)).W)
    (hb : bonus ph i < L) : 1 / 2 * inst.val i ≤ bonus ph i := by
  by_cases hh : i ∈ ph.stH.W
  · have hs : 1 / 2 ≤ L / d := (le_div_iff₀ d_pos).mpr (by
      linarith only [L_bounds.1, d_bounds.2])
    exact (mul_le_mul_of_nonneg_right hs (inst.val_nonneg i)).trans (second_slope hr hh hb)
  rw [bonus_eq (ph.lin_last_cover _ hi), ph.pricePaid_at_lin0 i (mem_sdiff.mpr ⟨hi, hh⟩)]
  exact (linPrice_zero_excess (inst.val_nonneg i)).ge

private theorem small_mass {b : ℝ} (hb : 0 < b) (h : mass (bonus ph) S < b)
    (hs : ∀ i ∈ S, b / d * inst.val i ≤ bonus ph i) : mass inst.val S < d := by
  by_contra! hn
  have he := mul_le_mul_of_nonneg_left hn (div_nonneg hb.le d_pos.le)
  rw [div_mul_cancel₀ _ d_pos.ne'] at he
  exact h.not_ge (he.trans (lower_sum hs))

private theorem half_sum {r : ℝ} (hr : r ≤ L) (ht : S ⊆ (ph.stLin (idx0 inst)).W)
    (hs : ∀ i ∈ S, Regular ph i) (hb : mass (bonus ph) S < r) :
    1 / 2 * mass inst.val S ≤ mass (bonus ph) S :=
  lower_sum fun i hi => half_slope (hs i hi) (ht hi) ((bonus_le ph hi).trans_lt (hb.trans_le hr))

private theorem zero_half (inst : Instance P I) :
    Half inst (lin (schedule inst)[idx0 inst] inst) :=
  linHalf inst (schedule_at_zero inst).ge

private theorem zero_small (c : Config inst Q q C)
    (ht : ¬HasFamily ph.stG.A q (C \ ph.stG.W) 3) :
    mass inst.val (C \ (ph.stLin (idx0 inst)).W) < 2 :=
  Half.triangle_free (zero_half inst) (c.rest (ph.stLin _))
    (no_family ht (ph.g_h_sub.trans ph.h_lin0_sub) (ph.g_h_cover.trans ph.h_lin0_cover))

private theorem tau_bonus (hi : i ∈ (ph.stLin (idxTau inst)).W) (hv : 1 / 5 < inst.val i) :
    γ ≤ bonus ph i := by
  rw [bonus_eq (ph.lin_last_cover _ hi)]
  have h := ph.pricePaid_le_tau i hi
  norm_num [τ] at h
  unfold γ
  linarith only [hv, h]

/-- A triangle avoiding the discount item either contributes extra payment by
time τ or survives long enough that any two of its items suffice. -/
private theorem discounted (c : Config inst Q q C) (h : Short ph C)
    (hi : i ∈ C ∩ ph.stG.W) (hu : u₀ ≤ inst.val i ∧ inst.val i ≤ u₂) :
    Receipt ph C := by
  obtain ⟨hiC, hiG⟩ := mem_inter.mp hi
  have hrem := h.erase hi (band_bonus hiG hu)
  by_cases ht : HasFamily ph.stG.A q (C \ ph.stG.W) 3
  · obtain ⟨K, hs, hk, t⟩ := ht
    have hC := hs.trans (sdiff_subset : C \ ph.stG.W ⊆ C)
    have hn : i ∉ K := fun h => (mem_sdiff.mp (hs h)).2 hiG
    let j := idxTau inst
    have hsub : K ⊆ C \ (ph.stLin j).W := by
      intro x hx
      refine mem_sdiff.mpr ⟨hC hx, fun hw => ?_⟩
      have hx' : x ∈ (C ∩ ph.stLast.W).erase i :=
        mem_erase.mpr ⟨ne_of_mem_of_not_mem hx hn, mem_inter.mpr ⟨hC hx, ph.lin_last_cover j hw⟩⟩
      exact hrem.not_ge ((tau_bonus hw (first_triangle_item (Z := ph.stG) t hk hx)).trans
        (bonus_le ph hx'))
    have ht' := (c.rest (ph.stLin j)).family hsub fun _ hx _ hy hne => t.ge hx hy hne
    apply paid_triangle c (mem_inter.mpr ⟨hiC, ph.g_last_cover hiG⟩) hC hn hk ht'
    intro x hx y hy hne
    have hr := schedule_range inst _ (List.getElem_mem j.isLt)
    have he := lin_triangle_pair_gt (Z := ph.stLin j) hr.1 hr.2 ht' hk hx hy hne
    rw [show (schedule inst)[j] = τ from schedule_at_tau inst, τ] at he
    have hp := (gPrice_band hu).1
    rw [ph.pricePaid_at_g i hiG]
    unfold u₀ at hp
    linarith only [hp, he, δ_bounds.1]
  let U := (ph.stLin (idx0 inst)).W
  have hiU : i ∈ C ∩ U := mem_inter.mpr ⟨hiC, ph.h_lin0_cover (ph.g_h_cover hiG)⟩
  have hh := ((bonus_nn ph).mono (erase_subset_erase i
    (inter_subset_inter (Subset.refl C) (ph.lin_last_cover (idx0 inst))))).trans_lt hrem
  have hs := half_sum (show γ ≤ L by unfold γ; linarith only [L_bounds.1])
    ((erase_subset _ (C ∩ U)).trans inter_subset_right)
    (fun _ hx => regular_of_small ((bonus_le ph hx).trans_lt hh)) hh
  have hv := hu.2
  unfold u₂ at hv
  unfold γ at hh
  have hc := c.value
  unfold R at hc
  exfalso
  linarith only [hc, hv, d_pos, zero_small (ph := ph) c ht, mass_split inst.val C U,
    mass_erase inst.val hiU, hs, hh]

private theorem no_caps (c : Config inst Q q C) (h : Short ph C)
    (h4 : ¬HasFamily ph.stG.A q (C \ ph.stG.W) 4) (hr : ∀ i ∈ C, Regular ph i) :
    False := by
  have hc := c.value
  unfold R at hc
  have hg := h.sub ph.g_last_cover
  have hsmall := small_mass (by linarith only [δ_bounds.1] : 0 < δ) hg fun i hi =>
    first_slope (hr i (mem_inter.mp hi).1) (mem_inter.mp hi).2 ((bonus_le ph hi).trans_lt hg)
  have hlarge : 3 ≤ mass inst.val (C \ ph.stG.W) := by
    linarith only [hc, hsmall, mass_split inst.val C ph.stG.W]
  have ht : ¬HasFamily ph.stG.A q (C \ ph.stG.W) 3 :=
    fun t => hlarge.not_gt (first_triangle (c.rest _) t h4)
  let U := (ph.stLin (idx0 inst)).W
  have hv : 1 + d < mass inst.val (C ∩ U) := by
    linarith only [hc, zero_small (ph := ph) c ht, mass_split inst.val C U]
  have hu := h.sub (ph.lin_last_cover (idx0 inst))
  -- Any exception to the half slope must be outside the first cover and cost at least L.
  obtain ⟨i, hi, he⟩ : ∃ i ∈ C ∩ U, bonus ph i < 1 / 2 * inst.val i := by
    by_contra! hn
    linarith only [lower_sum hn, hu, hv, d_pos, δ_bounds.2]
  obtain ⟨hiC, hiU⟩ := mem_inter.mp hi
  have hb : L ≤ bonus ph i :=
    le_of_not_gt fun hl => he.not_ge (half_slope (hr i hiC) hiU hl)
  have hiG : i ∈ C \ ph.stG.W := by
    refine mem_sdiff.mpr ⟨hiC, fun hg => he.not_ge ?_⟩
    have ht' : 1 / 2 ≤ δ / d := (le_div_iff₀ d_pos).mpr (by
      linarith only [δ_bounds.1, d_bounds.2])
    exact (mul_le_mul_of_nonneg_right ht' (inst.val_nonneg i)).trans
      (first_slope (hr i hiC) hg ((bonus_le ph hi).trans_lt hu))
  obtain ⟨a, ha⟩ := largest inst (show (C \ ph.stG.W).Nonempty from ⟨i, hiG⟩)
  have hi' : inst.val i < 7 / 8 := (ha.le i hiG).trans_lt (lt_of_not_ge fun hn =>
    hlarge.not_gt (first_triangle_free_large (c.rest _) ht ha hn))
  have hm : mass (bonus ph) ((C ∩ U).erase i) < L := by
    linarith only [mass_erase (bonus ph) hi, hu, hb, δ_bounds.2, L_bounds.1]
  have hs := half_sum le_rfl ((erase_subset i (C ∩ U)).trans inter_subset_right)
    (fun j hj => hr j (mem_inter.mp (mem_of_mem_erase hj)).1) hm
  linarith only [hs, mass_erase (bonus ph) hi, mass_erase inst.val hi, hi', hb, hu, hv,
    δ_bounds.2, L_bounds.1, d_bounds.1]

private theorem one_cap (c : Config inst Q q C) (h : Short ph C)
    (hi : i ∈ C ∩ ph.stG.W) (hc : g inst i = H)
    (hr : ∀ j ∈ C, j ≠ i → Regular ph j) : Receipt ph C := by
  obtain ⟨hiC, hiG⟩ := mem_inter.mp hi
  have hiH := ph.g_h_cover hiG
  by_cases ht : HasFamily ph.stH.A q (C \ ph.stH.W) 3
  · obtain ⟨K, hs, hk, t⟩ := ht
    apply paid_triangle c (mem_inter.mpr ⟨hiC, ph.g_last_cover hiG⟩) (hs.trans sdiff_subset)
      (fun h => (mem_sdiff.mp (hs h)).2 hiH) hk t
    intro x hx y hy hne
    rw [ph.pricePaid_at_g i hiG, hc]
    exact (second_triangle (Z := ph.stH) t hk hx hy hne).le
  have hrem := h.erase hi (cap_bonus hiG hc)
  have hb (U : Finset I) (hu : U ⊆ ph.stLast.W) :
      mass (bonus ph) ((C ∩ U).erase i) < L :=
    ((bonus_nn ph).mono (erase_subset_erase i (inter_subset_inter (Subset.refl C) hu))).trans_lt hrem
  have reg (U : Finset I) (j : I) (hj : j ∈ (C ∩ U).erase i) : Regular ph j :=
    hr j (mem_inter.mp (mem_of_mem_erase hj)).1 (mem_erase.mp hj).1
  have hv := c.value
  unfold R at hv
  have hthin := c.thin _ hiC
  have hH : 2 < mass inst.val (C \ ph.stH.W) := by
    have he := hb _ ph.h_last_cover
    have hm := small_mass (by linarith only [L_bounds.1] : 0 < L) he fun j hj =>
      second_slope (reg _ j hj) (mem_inter.mp (mem_of_mem_erase hj)).2
        ((bonus_le ph hj).trans_lt he)
    linarith only [hv, hthin, hm, mass_erase inst.val (mem_inter.mpr ⟨hiC, hiH⟩),
      mass_split inst.val C ph.stH.W]
  let U := (ph.stLin (idx0 inst)).W
  have h0 : 2 + d - 2 * L < mass inst.val (C \ U) := by
    have he := hb U (ph.lin_last_cover _)
    have hm := half_sum le_rfl ((erase_subset i (C ∩ U)).trans inter_subset_right) (reg U) he
    have hiU := mem_inter.mpr ⟨hiC, ph.h_lin0_cover hiH⟩
    linarith only [hv, hthin, hm, he, mass_erase inst.val hiU, mass_split inst.val C U]
  have hn : (C \ U).Nonempty := by
    by_contra! he
    rw [he, mass_empty] at h0
    linarith only [h0, d_pos, L_bounds.2]
  obtain ⟨a, ha⟩ := largest inst hn
  have ha' := Half.triangle_free_bound (zero_half inst) (c.rest (ph.stLin (idx0 inst)))
    (no_family ht ph.h_lin0_sub ph.h_lin0_cover) ha
  have hm := sdiff_subset_sdiff_right C ph.h_lin0_cover ha.mem
  obtain ⟨b, hmax⟩ := largest inst (show (C \ ph.stH.W).Nonempty from ⟨a, hm⟩)
  have hbig : 81 / 100 ≤ inst.val b := by
    linarith only [ha', h0, hmax.le _ hm, d_bounds.1, L_bounds.2]
  exact (hH.not_ge (second_triangle_free (c.rest _) ht hmax hbig).le).elim

/-! When two first payments are capped, the missing amount is H d.
At a late crossing of one, the schedule forces the entire step value to be paid. -/

private theorem before_crossing (S : Finset I) (l j : Idx inst) (hj : j.val = l.val + 1)
    (hl : 1 + (schedule inst)[l] < mass inst.val S) :
    1 + (schedule inst)[j] ≤ mass inst.val S := by
  have h : (schedule inst)[j] ≤ 1 / 6 :=
    (schedule_range inst _ (List.getElem_mem j.isLt)).2
  rcases le_or_gt (1 / 6) (mass inst.val S - 1) with he | he
  · linarith only [h, he]
  have hp : 0 ≤ (schedule inst)[l] := (schedule_range inst _ (List.getElem_mem l.isLt)).1
  obtain ⟨m, hm⟩ := List.mem_iff_get.mp (schedule_mem_subset inst S (by linarith only [hp, hl]) he)
  change (schedule inst)[m] = _ at hm
  have hlt : l < m := lt_of_not_ge fun hn => by
    linarith only [hl, hm, schedule_mono hn]
  have hle : j ≤ m := by
    change l.val < m.val at hlt
    change j.val ≤ m.val
    omega
  linarith only [hm, schedule_mono hle]

private theorem residual_test (c : Config inst Q q C) (ph : PhasesV3 Q A) (j : Idx inst)
    (hv : 1 < mass inst.val (C \ (ph.stLin j).W)) :
    1 + (schedule inst)[j] < mass inst.val (C \ (ph.stLin j).W) := by
  have ht := schedule_range inst _ (List.getElem_mem j.isLt)
  exact (lin_residual_dichotomy ht.1 ht.2 (c.rest (ph.stLin j))).resolve_left hv.not_gt

private theorem crossing_rate {t v : ℝ} (ht : d < t) (hv : t ≤ v) :
    H * d ≤ 13 * v / (2 + t) := by
  rw [le_div_iff₀ (by linarith only [d_pos, ht] : 0 < 2 + t)]
  have hp : 0 ≤ 13 - H * d := by linarith only [coupled.2.2.1, H_bounds.1]
  linarith only [mul_le_mul_of_nonneg_left ht.le hp, congrArg (· * d) H_eq, hv]

private theorem crossing_payment (c : Config inst Q q C) {D : Finset I}
    (hD : D ⊆ C ∩ ph.stG.W) (hv : mass inst.val D < 2)
    (hf : mass inst.val (C \ ph.stLast.W) ≤ 1) :
    H * d ≤ mass ph.pricePaid ((C ∩ ph.stLast.W) \ D) := by
  let T := univ.filter (fun j : Idx inst => mass inst.val (C \ (ph.stLin j).W) ≤ 1)
  have hn : T.Nonempty :=
    ⟨idxLast inst, mem_filter.mpr ⟨mem_univ _, by rwa [ph.lin_last_W]⟩⟩
  let j := T.min' hn
  have hj : mass inst.val (C \ (ph.stLin j).W) ≤ 1 := (mem_filter.mp (T.min'_mem hn)).2
  rcases le_or_gt (schedule inst)[j] d with ht | ht
  · let U := C ∩ (ph.stLin j).W
    have hsub : D ⊆ U :=
      hD.trans (inter_subset_inter Subset.rfl (ph.g_h_cover.trans (ph.h_lin_cover j)))
    have hc := c.value
    unfold R at hc
    have he : d ≤ mass inst.val (U \ D) := by
      linarith only [hv, hc, mass_diff inst.val hsub, mass_split inst.val C (ph.stLin j).W, hj]
    have hm : U \ D ⊆ (C ∩ ph.stLast.W) \ D :=
      sdiff_subset_sdiff (inter_subset_inter Subset.rfl (ph.lin_last_cover j)) Subset.rfl
    refine (mul_le_mul_of_nonneg_left he (show 0 ≤ H by linarith only [H_bounds.1])).trans
      (le_trans ?_ (ph.pricePaid_nonneg.mono hm))
    exact lower_sum fun _ hi => ph.pricePaid_le_d j ht _ (mem_inter.mp (mem_sdiff.mp hi).1).2
  have hj0 : 0 < j.val := by
    by_contra! hz
    have he : j = idx0 inst := Fin.ext (Nat.eq_zero_of_le_zero hz)
    exact d_pos.not_gt (ht.trans_le ((schedule_mono he.le).trans_eq (schedule_at_zero inst)))
  let l : Idx inst := ⟨j.val - 1, by omega⟩
  have hstep : j.val = l.val + 1 := (Nat.sub_add_cancel hj0).symm
  have hlt : l < j := show l.val < j.val by omega
  have hl : 1 < mass inst.val (C \ (ph.stLin l).W) := by
    by_contra! he
    exact hlt.not_ge (T.min'_le l (mem_filter.mpr ⟨mem_univ _, he⟩))
  let U := (C \ (ph.stLin l).W) \ (C \ (ph.stLin j).W)
  have hu : (schedule inst)[j] ≤ mass inst.val U := by
    have he := before_crossing _ l j hstep (residual_test c ph l hl)
    linarith only [he, hj, mass_diff inst.val (sdiff_subset_sdiff_right C (ph.lin_cover hlt.le))]
  have fresh (i : I) (hi : i ∈ U) : i ∈ (ph.stLin j).W \ (ph.stLin l).W := by
    obtain ⟨hi, hj⟩ := mem_sdiff.mp hi
    obtain ⟨hiC, hl⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨by_contra fun hn => hj (mem_sdiff.mpr ⟨hiC, hn⟩), hl⟩
  have hsub : U ⊆ (C ∩ ph.stLast.W) \ D := by
    intro i hi
    obtain ⟨hj', hl'⟩ := mem_sdiff.mp (fresh _ hi)
    have hiC := (mem_sdiff.mp (mem_sdiff.mp hi).1).1
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hiC, ph.lin_last_cover j hj'⟩,
      fun h => hl' (ph.h_lin_cover l (ph.g_h_cover (mem_inter.mp (hD h)).2))⟩
  have he : mass ph.pricePaid U = mass (lin (schedule inst)[j] inst) U :=
    sum_congr rfl fun i hi => ph.pricePaid_at_step j hj0 i (fresh i hi)
  apply le_trans _ (ph.pricePaid_nonneg.mono hsub)
  rw [he, mass_lin]
  exact crossing_rate ht hu

private theorem two_caps (c : Config inst Q q C)
    (h4 : ¬HasFamily ph.stG.A q (C \ ph.stG.W) 4)
    (hi : i ∈ C ∩ ph.stG.W) (hj : j ∈ C ∩ ph.stG.W)
    (hne : i ≠ j) (hiH : g inst i = H) (hjH : g inst j = H) : Receipt ph C := by
  have hD := insert_subset hi (singleton_subset_iff.mpr hj)
  have hsub := hD.trans (inter_subset_inter Subset.rfl ph.g_last_cover)
  have hp : mass ph.pricePaid {i,j} = 2 * H := by
    rw [mass_pair _ hne, ph.pricePaid_at_g i (mem_inter.mp hi).2,
      ph.pricePaid_at_g j (mem_inter.mp hj).2, hiH, hjH, two_mul]
  rcases le_or_gt (mass inst.val (C \ ph.stLast.W)) 1 with hf | hf
  · have hv : mass inst.val {i,j} < 2 := by
      rw [mass_pair _ hne]
      linarith only [c.thin _ (mem_inter.mp hi).1, c.thin _ (mem_inter.mp hj).1]
    have hb := crossing_payment (ph := ph) c hD hv hf
    refine ⟨emptyPacking _, fun _ hd => (lt_irrefl (0 : ℝ) hd).elim, ?_⟩
    rw [show (emptyPacking ph.stLast.A).val = 0 by simp [emptyPacking, Packing.val, objective]]
    linarith only [hp, hb, mass_diff ph.pricePaid hsub, coupled.2.2.1]
  obtain ⟨pk, hs, hv⟩ := base_packing (ph := ph) c h4
  have hh := residual_test c ph (idxLast inst) (by rwa [ph.lin_last_W])
  rw [ph.lin_last_W, schedule_at_last] at hh
  refine ⟨pk, hs, ?_⟩
  linarith only [hp, hh, hv, ph.pricePaid_nonneg.mono hsub, H_bounds.1]

/-- Every thin configuration at the radical threshold earns thirteen units.
All positive columns use only its items outside the final cover. -/
theorem configuration_receipt (ph : PhasesV3 Q A) (hq : q ∈ Q) (hC : C ⊆ inst.desires q)
    (ht : Thin inst C) (hv : R ≤ mass inst.val C) :
    ∃ pk : Packing ph.stLast.A, (∀ d, 0 < pk.wt d → d.items ⊆ C \ ph.stLast.W) ∧
      13 ≤ mass ph.pricePaid (C ∩ ph.stLast.W) + 6 * pk.val := by
  have c : Config inst Q q C := ⟨hq, hC, ht, hv⟩
  change Receipt ph C
  by_cases h4 : HasFamily ph.stG.A q (C \ ph.stG.W) 4
  · exact first_four_receipt c h4
  by_contra hf
  have h := short_of_failure c h4 hf
  by_cases hu : ∃ i ∈ C ∩ ph.stG.W, u₀ ≤ inst.val i ∧ inst.val i ≤ u₂
  · obtain ⟨i, hi, he⟩ := hu
    exact hf (discounted c h hi he)
  have reg (i : I) (hi : i ∈ C) (hn : i ∈ C ∩ ph.stG.W → g inst i ≠ H) :
      Regular ph i := by
    intro hg
    have he := mem_inter.mpr ⟨hi, hg⟩
    exact ⟨fun hb => hu ⟨i, he, hb⟩, (g_H inst i).lt_of_ne (hn he)⟩
  by_cases h1 : ∃ i ∈ C ∩ ph.stG.W, g inst i = H
  · obtain ⟨i, hi, hiH⟩ := h1
    by_cases h2 : ∃ j ∈ C ∩ ph.stG.W, i ≠ j ∧ g inst j = H
    · obtain ⟨j, hj, hne, hjH⟩ := h2
      exact hf (two_caps c h4 hi hj hne hiH hjH)
    exact hf (one_cap c h hi hiH fun j hj hn =>
      reg j hj fun hm he => h2 ⟨j, hm, hn.symm, he⟩)
  exact no_caps c h h4 fun i hi => reg i hi fun hm he => h1 ⟨i, hm, he⟩

/-! Aggregate local receipts using the thin configuration weights. The same
finite-sum identity computes the item loads, the objective and total payments. -/

private def weighted (x : ThinCLP inst Q R) (v : P → Finset I → ℝ) : ℝ :=
  ∑ p ∈ Q, ∑ C, x.x p C * v p C

private theorem weighted_mono (x : ThinCLP inst Q R) {u v : P → Finset I → ℝ}
    (h : ∀ p ∈ Q, ∀ C, x.x p C ≠ 0 → u p C ≤ v p C) :
    weighted x u ≤ weighted x v := by
  apply sum_le_sum
  intro p hp
  apply sum_le_sum
  intro C _
  by_cases hx : x.x p C = 0
  · simp only [hx, zero_mul, le_refl]
  exact mul_le_mul_of_nonneg_left (h p hp C hx) (x.nonneg p C)

private theorem weighted_sum {J : Type*} (x : ThinCLP inst Q R) (U : Finset J) (a : J → ℝ)
    (v : P → Finset I → J → ℝ) :
    (∑ j ∈ U, a j * weighted x (fun p C => v p C j)) =
      weighted x (fun p C => ∑ j ∈ U, a j * v p C j) := by
  simp only [weighted, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  exact sum_congr rfl fun C _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

private theorem weighted_item (x : ThinCLP inst Q R) (i : I) {b : ℝ} (hb : 0 ≤ b)
    (v : P → Finset I → ℝ) (hle : ∀ p C, v p C ≤ b)
    (hz : ∀ p C, i ∉ C → v p C = 0) : weighted x v ≤ b := by
  calc
    weighted x v ≤ weighted x (fun _ C => if i ∈ C then b else 0) := by
      apply weighted_mono
      intro p _ C _
      split
      · exact hle p C
      · rename_i hi
        exact (hz p C hi).le
    _ = (∑ p ∈ Q, ∑ C : Finset I with i ∈ C, x.x p C) * b := by
      simp only [weighted, sum_mul, sum_filter, mul_ite, ite_mul, mul_zero, zero_mul]
    _ ≤ b := mul_le_of_le_one_left hb (x.load i)

private theorem weighted_paid (x : ThinCLP inst Q R) (ph : PhasesV3 Q A) :
    weighted x (fun _ C => mass ph.pricePaid (C ∩ ph.stLast.W)) ≤ 13 * ph.N := by
  let v := fun (_ : P) (C : Finset I) (i : I) => if i ∈ C then (1 : ℝ) else 0
  have he (p : P) (C : Finset I) : mass ph.pricePaid (C ∩ ph.stLast.W) =
      ∑ i ∈ ph.stLast.W, ph.pricePaid i * v p C i := by
    have h : ph.stLast.W.filter (· ∈ C) = C ∩ ph.stLast.W := by ext; simp [and_comm]
    rw [← h, mass, sum_filter]
    simp only [v, mul_ite, mul_one, mul_zero]
  rw [show (fun (_ : P) C => mass ph.pricePaid (C ∩ ph.stLast.W)) =
      (fun p C => ∑ i ∈ ph.stLast.W, ph.pricePaid i * v p C i) from
    funext fun p => funext (he p), ← weighted_sum]
  refine le_trans (sum_le_sum fun i _ => ?_) ph.paid_le
  apply mul_le_of_le_one_right (ph.pricePaid_nonneg i)
  exact weighted_item x i zero_le_one _ (fun _ C => by by_cases hi : i ∈ C <;> simp [v, hi])
    (fun _ _ hi => by simp [v, hi])

private theorem weighted_packing (x : ThinCLP inst Q R) (pk : P → Finset I → Packing A)
    (hs : ∀ p C d, 0 < (pk p C).wt d → d.items ⊆ C) :
    ∃ total : Packing A, total.val = weighted x (fun p C => (pk p C).val) := by
  let wt := fun d => weighted x (fun p C => (pk p C).wt d)
  have nn : NN wt := fun _ => sum_nonneg fun p _ =>
    sum_nonneg fun C _ => mul_nonneg (x.nonneg p C) ((pk p C).nn _)
  have live (d) (hd : 0 < wt d) : Live A d := by
    by_contra hn
    apply hd.ne'
    apply sum_eq_zero
    intro p _
    apply sum_eq_zero
    intro C _
    have he := le_antisymm (not_lt.mp (mt ((pk p C).live d) hn)) ((pk p C).nn d)
    exact mul_eq_zero_of_right _ he
  have feas (i) : load wt i ≤ dynCap A i := by
    unfold load wt
    rw [weighted_sum x _ _ (fun p C => (pk p C).wt)]
    exact weighted_item x i (cap_nn A i) _ (fun p C => (pk p C).feasible i)
      (fun p C hi => (pk p C).load_zero_of_support (hs p C) hi)
  exact ⟨⟨wt, nn, live, feas⟩, weighted_sum x univ price (fun p C => (pk p C).wt)⟩

private theorem weighted_receipts (x : ThinCLP inst Q R) (u v : P → Finset I → ℝ)
    (h : ∀ p ∈ Q, ∀ C, x.x p C ≠ 0 → 13 ≤ u p C + 6 * v p C) :
    13 * ((Q.card - (fats inst Q).card : ℕ) : ℝ) ≤ weighted x u + 6 * weighted x v := by
  calc
    _ = weighted x (fun _ _ => 13) := by
      rw [← x.total, mul_comm]
      simp only [weighted, sum_mul]
    _ ≤ weighted x (fun p C => u p C + 6 * v p C) := weighted_mono x h
    _ = _ := by
      simp only [weighted, mul_add, sum_add_distrib, mul_sum]
      exact congrArg (_ + ·) (sum_congr rfl fun p _ =>
        sum_congr rfl fun C _ => mul_left_comm (x.x p C) 6 (v p C))

/-- The thin demand is covered by the total number of explosions and the
rank of the final state. -/
theorem thin_demand_bound (x : ThinCLP inst Q R) (ph : PhasesV3 Q A) :
    Q.card - (fats inst Q).card ≤ ph.stLast.A.rank + ph.N := by
  have hx (p : P) (C : Finset I) :
      ∃ pk : Packing ph.stLast.A, (∀ d, 0 < pk.wt d → d.items ⊆ C) ∧
        (p ∈ Q → x.x p C ≠ 0 → 13 ≤ mass ph.pricePaid (C ∩ ph.stLast.W) + 6 * pk.val) := by
    by_cases h : p ∈ Q ∧ x.x p C ≠ 0
    · obtain ⟨hd, ht, hv⟩ := x.support p h.1 C h.2
      obtain ⟨pk, hs, hr⟩ := configuration_receipt ph h.1 hd ht hv
      exact ⟨pk, fun d hp => (hs d hp).trans sdiff_subset, fun _ _ => hr⟩
    exact ⟨emptyPacking _, fun _ hd => (lt_irrefl (0 : ℝ) hd).elim,
      fun hp hc => (h ⟨hp, hc⟩).elim⟩
  choose pk hs hr using hx
  obtain ⟨total, htotal⟩ := weighted_packing x pk hs
  have he := weighted_receipts x (fun _ C => mass ph.pricePaid (C ∩ ph.stLast.W))
    (fun p C => (pk p C).val) (fun p hp C hc => hr p C hp hc)
  rw [← htotal] at he
  have hb := terminal_packing_rank ph.stLast ph.stLast.A (.refl _) total
  have h : ((Q.card - (fats inst Q).card : ℕ) : ℝ) ≤ (ph.stLast.A.rank : ℝ) + ph.N := by
    linarith only [he, hb, weighted_paid x ph]
  exact_mod_cast h

theorem eta_bound (hc : CLPFeasible inst R) (Q : Finset P) :
    (Q.card : WithTop ℕ) ≤ eta (initial inst Q) := by
  rcases stage2_reduction_v3 Q hc with he | ⟨_, ⟨x⟩, A, ph, _, he⟩
  · exact he
  apply le_trans _ he
  exact WithTop.coe_le_coe.mpr (Nat.sub_le_iff_le_add.mp (thin_demand_bound x ph))

theorem allocation_at_R (hc : CLPFeasible inst R) : HasAllocation inst 1 :=
  hasAllocation_of_transversal inst 1
    (independent_transversal_of_eta (allocationGraph inst 1) Bundle.player (eta_bound hc))

/-- The nonpositive case needs no scaling. For positive thresholds the original
LP weights work unchanged after all item values are multiplied by R / T. -/
theorem allocation_at_factor (inst : Instance P I) (T : ℝ) (hc : CLPFeasible inst T)
    {r : ℝ} (hr : R ≤ r) : HasAllocation inst (T / r) := by
  have hR : 0 < R := by unfold R; linarith only [d_pos]
  rcases le_or_gt T 0 with ht | ht
  · refine ⟨fun _ => ∅, fun _ => empty_subset _, fun _ _ _ => by simp, fun _ => ?_⟩
    rw [sum_empty]
    exact div_nonpos_of_nonpos_of_nonneg ht (hR.le.trans hr)
  have hs := div_pos hR ht
  let scaled : Instance P I :=
    ⟨fun i => (R / T) * inst.val i, fun i => mul_nonneg hs.le (inst.val_nonneg i), inst.desires⟩
  have he (C : Finset I) :
      (∑ i ∈ C, scaled.val i) = R / T * ∑ i ∈ C, inst.val i := (mul_sum _ _ _).symm
  have hscaled : CLPFeasible scaled R := by
    obtain ⟨x, hx, hsup, hp, hl⟩ := hc
    refine ⟨x, hx, fun p C hn => ?_, hp, hl⟩
    obtain ⟨hd, hv⟩ := hsup p C hn
    refine ⟨hd, ?_⟩
    rw [he]
    exact (div_mul_cancel₀ R ht.ne').symm.le.trans (mul_le_mul_of_nonneg_left hv hs.le)
  obtain ⟨S, hd, hdis, hv⟩ := allocation_at_R hscaled
  refine ⟨S, hd, hdis, fun p => (div_le_div_of_nonneg_left ht.le hR hr).trans ?_⟩
  have hp := hv p
  rw [he, div_mul_eq_mul_div, le_div_iff₀ ht, one_mul, mul_comm] at hp
  exact (div_le_iff₀ hR).mpr hp

end V3

/-- The radical Configuration-LP integrality gap bound for restricted Santa Claus. -/
theorem santa_claus_clp_gap_radical {P I : Type*} [Fintype P] [DecidableEq P]
    [Fintype I] [DecidableEq I] (inst : Instance P I) (T : ℝ)
    (hCLP : CLPFeasible inst T) :
    HasAllocation inst (T / (3 + (5 * Real.sqrt 205 - 41) / 246)) :=
  V3.allocation_at_factor inst T hCLP le_rfl

theorem santa_claus_clp_gap_decimal {P I : Type*} [Fintype P] [DecidableEq P]
    [Fintype I] [DecidableEq I] (inst : Instance P I) (T : ℝ)
    (hCLP : CLPFeasible inst T) :
    HasAllocation inst (T / (3124346 / 1000000 : ℝ)) :=
  V3.allocation_at_factor inst T hCLP V3.R_lt_decimal.le

theorem santa_claus_clp_gap_25_8 {P I : Type*} [Fintype P] [DecidableEq P]
    [Fintype I] [DecidableEq I] (inst : Instance P I) (T : ℝ)
    (hCLP : CLPFeasible inst T) :
    HasAllocation inst ((8 / 25 : ℝ) * T) := by
  rw [show (8 / 25 : ℝ) * T = T / (25 / 8) by ring]
  exact V3.allocation_at_factor inst T hCLP V3.R_lt_25_8.le

theorem santa_claus_clp_gap_319_102 {P I : Type*} [Fintype P] [DecidableEq P]
    [Fintype I] [DecidableEq I] (inst : Instance P I) (T : ℝ)
    (hCLP : CLPFeasible inst T) :
    HasAllocation inst ((102 / 319 : ℝ) * T) := by
  rw [show (102 / 319 : ℝ) * T = T / (319 / 102) by ring]
  exact V3.allocation_at_factor inst T hCLP V3.R_lt_319_102.le

theorem santa_claus_clp_gap_R_bounds :
    (3124345956570 : ℝ) / 10 ^ 12 < 3 + (5 * Real.sqrt 205 - 41) / 246 ∧
      3 + (5 * Real.sqrt 205 - 41) / 246 < (3124345956571 : ℝ) / 10 ^ 12 := by
  refine ⟨?_, V3.R_lt⟩
  change (3124345956570 : ℝ) / 10 ^ 12 < 3 + V3.d
  linarith only [V3.d_bounds.1]

end SantaClausGap
