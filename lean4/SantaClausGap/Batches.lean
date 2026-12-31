module

public import SantaClausGap.Stops
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

/-! Dynamic capacities, optimal packings and explosion batches (Section 4). -/

@[expose] public section

noncomputable section
open Finset
namespace SantaClausGap
open State

variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
  {inst : Instance P I} {p : PriceParams} {a b c i j k x y : I} {S T K D U : Finset I}
  {A B C : State inst} {v w u z : Bundle inst 1} {Q : Finset P} {q : P}
  {n : ℕ} {Z : StoppedState inst Q (f p inst)}

def NonunitItem (A : State inst) (i : I) : Prop :=
  ∃ v ∈ A.V, 3 ≤ v.items.card ∧ i ∈ v.items

open scoped Classical in
def dynCap (A : State inst) (i : I) : ℝ :=
  if NonunitItem A i then inst.val i else 1

theorem cap_large (hv : v ∈ A.V) (hc : 3 ≤ v.items.card) (hi : i ∈ v.items) :
    dynCap A i = inst.val i := ite_eq_left (show NonunitItem A i from ⟨v,hv,hc,hi⟩)

theorem cap_nn (A : State inst) : NN (dynCap A) := by
  intro i
  unfold dynCap
  split
  · exact inst.val_nonneg _
  · exact zero_le_one

theorem cap_le (A : State inst) (i : I) : dynCap A i ≤ 1 := by
  unfold dynCap
  split
  · rename_i h
    obtain ⟨v,_,hc,hi⟩ := h
    exact (v.item_lt (by omega) hi).le
  exact le_rfl

theorem cap_mono (h : State.Sub A B) (i : I) : dynCap A i ≤ dynCap B i := by
  by_cases hi : NonunitItem B i
  · obtain ⟨v,hv,hc,hi⟩ := hi
    rw [cap_large hv hc hi,cap_large (h.verts hv) hc hi]
  simpa only [dynCap,ite_eq_right hi] using cap_le A i

theorem cap_mass (hv : v ∈ A.V) (hc : 3 ≤ v.items.card) :
    mass (dynCap A) v.items = mass inst.val v.items :=
  sum_congr rfl fun _ hi => cap_large hv hc hi

theorem cap_lt (hv : v ∈ A.V) (hc : 3 ≤ v.items.card) :
    mass (dynCap A) v.items < 3 / 2 := by
  rw [cap_mass hv hc]
  have h := v.value_le_size (by decide : 2 ≤ 3) hc
  norm_num at h
  exact h

theorem cap_proper (hv : v ∈ A.V) (hs : S ⊂ v.items) : mass (dynCap A) S ≤ 1 := by
  by_cases hc : 3 ≤ v.items.card
  · have h : mass (dynCap A) S = mass inst.val S :=
      sum_congr rfl fun _ hi => cap_large hv hc (hs.1 hi)
    exact h.trans_le (v.small hs).le
  have h := card_lt_card hs
  have he := mass_const (A := S) (fun i _ => cap_le A i)
  have hb : (S.card : ℝ) ≤ 1 := by exact_mod_cast (show S.card ≤ 1 by omega)
  linarith only [he,hb]

theorem cap_add (hv : v ∈ A.V) (hi : i ∈ v.items) :
    mass (dynCap A) v.items ≤ dynCap A i + 1 := by
  linarith only [cap_proper hv (erase_ssubset hi),mass_erase (dynCap A) hi]

theorem cap_two (hv : v ∈ A.V) : mass (dynCap A) v.items ≤ 2 := by
  obtain ⟨i,hi⟩ := v.nonempty
  linarith only [cap_add hv hi,cap_le A i]

/-- The left summand indexes individual vertices, the right labelled triangles.
The ambient index type is fixed so weights can be transported between states. -/
abbrev Column (inst : Instance P I) := Bundle inst 1 ⊕ (P × Finset I)

namespace Column
def items : Column inst → Finset I
  | .inl v => v.items
  | .inr t => t.2

def price : Column inst → ℝ
  | .inl _ => 1
  | .inr _ => 2

def Live (A : State inst) : Column inst → Prop
  | .inl v => v ∈ A.V ∧ 2 ≤ v.items.card ∧ v.items.card ≤ 6
  | .inr t => Family A t.1 t.2 ∧ t.2.card = 3

theorem Live.size {d : Column inst} (h : Live A d) : 2 ≤ d.items.card := by
  cases d with
  | inl v => exact h.2.1
  | inr t => exact h.2.symm ▸ (by decide : 2 ≤ 3)

def inc (i : I) (d : Column inst) : ℝ := if i ∈ d.items then 1 else 0

def load (x : Column inst → ℝ) (i : I) := ∑ d, inc i d * x d

def objective (x : Column inst → ℝ) := ∑ d, price d * x d

end Column
open Column

structure Packing (A : State inst) where
  wt : Column inst → ℝ
  nn : NN wt
  live : ∀ d, 0 < wt d → Live A d
  feasible : ∀ i, load wt i ≤ dynCap A i

namespace Packing
variable (X : Packing A)

def val := objective X.wt
def support := univ.filter fun d => 0 < X.wt d
def Tight (i : I) := load X.wt i = dynCap A i
def Optimal := ∀ Y : Packing A, Y.val ≤ X.val

theorem mem {d : Column inst} : d ∈ X.support ↔ 0 < X.wt d := by simp [support]
theorem pos {d : Column inst} (h : d ∈ X.support) : 0 < X.wt d := X.mem.mp h
theorem valid {d : Column inst} (h : d ∈ X.support) : Live A d := X.live _ (X.pos h)

theorem sum_support (g : Column inst → ℝ) :
    ∑ d ∈ X.support, g d * X.wt d = ∑ d, g d * X.wt d := by
  refine sum_subset (subset_univ _) ?_
  intro d _ hd
  rw [le_antisymm (not_lt.mp (mt X.mem.mpr hd)) (X.nn d),mul_zero]

theorem bound (d : Column inst) : X.wt d ≤ 1 := by
  rcases (X.nn d).eq_or_lt with he | hp
  · exact he.symm.trans_le zero_le_one
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (X.live d hp).size)
  have hn (e : Column inst) (_ : e ∈ univ) : 0 ≤ inc i e * X.wt e := by
    apply mul_nonneg _ (X.nn e)
    unfold inc
    split <;> norm_num
  have hs := single_le_sum hn (mem_univ d)
  rw [inc,ite_eq_left hi,one_mul] at hs
  exact hs.trans ((X.feasible i).trans (cap_le A i))

/-- Trivial kernel of the matrix on positive columns and tight rows. -/
def Extreme : Prop :=
  ∀ d : Column inst → ℝ, (∀ e, e ∉ X.support → d e = 0) →
    (∀ i, X.Tight i → load d i = 0) → ∀ e, d e = 0

end Packing

open Filter Topology

private def feasibleSet (A : State inst) : Set (Column inst → ℝ) :=
  {x | (∀ d, 0 ≤ x d) ∧ (∀ d, ¬ Live A d → x d ≤ 0) ∧ ∀ i, load x i ≤ dynCap A i}

private theorem mem_feasible {x : Column inst → ℝ} :
    x ∈ feasibleSet A ↔ ∃ X : Packing A, X.wt = x := by
  constructor
  · rintro ⟨hn,hl,hf⟩
    exact ⟨⟨x,hn,fun d hd => by_contra fun h => hd.not_ge (hl d h),hf⟩,rfl⟩
  rintro ⟨X,rfl⟩
  exact ⟨X.nn,fun d hd => not_lt.mp (mt (X.live d) hd),X.feasible⟩

private theorem compact_packings (A : State inst) : IsCompact (feasibleSet A) := by
  refine (isCompact_Icc (a := (0 : Column inst → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · unfold feasibleSet
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun d => isClosed_le continuous_const (continuous_apply d)).inter
      ((isClosed_iInter fun d => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply d) continuous_const).inter
        (isClosed_iInter fun i => isClosed_le (continuous_finsetSum _ fun d _ =>
          continuous_const.mul (continuous_apply d)) continuous_const))
  intro x hx
  obtain ⟨X,rfl⟩ := mem_feasible.mp hx
  exact ⟨X.nn,X.bound⟩

private theorem continuous_obj : Continuous (objective (inst := inst)) :=
  continuous_finsetSum _ fun d _ => continuous_const.mul (continuous_apply d)

private def energy (x : Column inst → ℝ) := ∑ d, x d ^ 2

private theorem secondary_optimum (A : State inst) :
    ∃ X : Packing A, X.Optimal ∧ ∀ Y : Packing A, Y.val = X.val → energy Y.wt ≤ energy X.wt := by
  have hc := compact_packings A
  have hz : (feasibleSet A).Nonempty :=
    ⟨0,fun _ => le_rfl,fun _ _ => le_rfl,fun i => by simpa [load] using cap_nn A i⟩
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn hz continuous_obj.continuousOn
  have h := hc.inter_right (isClosed_eq continuous_obj (continuous_const (y := objective x)))
  have he : Continuous (energy (inst := inst)) :=
    continuous_finsetSum _ fun d _ => (continuous_apply d).pow 2
  obtain ⟨y,⟨hy,hy'⟩,he'⟩ := h.exists_isMaxOn ⟨x,hx,rfl⟩ he.continuousOn
  obtain ⟨X,rfl⟩ := mem_feasible.mp hy
  change X.val = objective x at hy'
  exact ⟨X,fun Y => (hm (mem_feasible.mpr ⟨Y,rfl⟩)).trans_eq hy'.symm,
    fun Y hY => he' ⟨mem_feasible.mpr ⟨Y,rfl⟩,hY.trans hy'⟩⟩

private def shift (x d : Column inst → ℝ) (t : ℝ) (e : Column inst) := x e + t * d e

private theorem shift_sum (g x d : Column inst → ℝ) (t : ℝ) :
    ∑ e, g e * shift x d t e = ∑ e, g e * x e + t * ∑ e, g e * d e := by
  simp only [shift,mul_add,mul_sum,sum_add_distrib,mul_left_comm t]

private theorem perturb (X : Packing A) (d : Column inst → ℝ)
    (hs : ∀ e, e ∉ X.support → d e = 0) (ht : ∀ i, X.Tight i → load d i = 0)
    (g : ℝ → ℝ) (hg : Continuous g) (hg0 : g 0 = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), shift X.wt d (g t) ∈ feasibleSet A := by
  have h (a b : ℝ) : Continuous (fun t => a + g t * b) :=
    continuous_const.add (hg.mul continuous_const)
  refine Eventually.and (eventually_all.mpr fun e => ?_) (Eventually.and
    (Eventually.of_forall fun t e he => ?_) (eventually_all.mpr fun i => ?_))
  · by_cases he : e ∈ X.support
    · exact ((isOpen_lt continuous_const (h (X.wt e) (d e))).eventually_mem
        (show (0 : ℝ) ∈ {t | 0 < X.wt e + g t * d e} by simpa [hg0] using X.pos he)).mono
        fun _ ha => le_of_lt ha
    exact Eventually.of_forall fun t => by simpa [shift,hs e he] using X.nn e
  · have hn := mt (X.live e) he
    simpa [shift,hs e (mt X.pos hn)] using not_lt.mp hn
  · have eq (t : ℝ) : load (shift X.wt d (g t)) i = load X.wt i + g t * load d i :=
      shift_sum _ _ _ _
    rcases (X.feasible i).eq_or_lt with he|hl
    · exact Eventually.of_forall fun t => by rw [eq,ht i he,mul_zero,add_zero,he]
    exact ((isOpen_lt (h (load X.wt i) (load d i)) continuous_const).eventually_mem
      (show (0 : ℝ) ∈ {t | load X.wt i + g t * load d i < dynCap A i} by
        simpa [hg0] using hl)).mono fun t ha => (eq t).trans_le (le_of_lt ha)

theorem extreme_optimum (A : State inst) : ∃ X : Packing A, X.Optimal ∧ X.Extreme := by
  obtain ⟨X,ho,he⟩ := secondary_optimum A
  refine ⟨X,ho,?_⟩
  intro d hs ht
  have h := (perturb X d hs ht id continuous_id rfl).and
    (perturb X d hs ht Neg.neg continuous_id.neg neg_zero)
  obtain ⟨t,hp,h₁,h₂⟩ := (Eventually.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))
    (h.filter_mono nhdsWithin_le_nhds)).exists
  change 0 < t at hp
  obtain ⟨Y,hy⟩ := mem_feasible.mp h₁
  obtain ⟨W,hw⟩ := mem_feasible.mp h₂
  have hsum : Y.val + W.val = 2 * X.val := by
    unfold Packing.val objective
    rw [hy,hw,shift_sum,shift_sum]
    simp only [id_eq, neg_mul]
    ring
  have e₁ := he Y (by linarith only [hsum,ho W,ho Y])
  have e₂ := he W (by linarith only [hsum,ho W,ho Y])
  rw [hy,id_eq] at e₁
  rw [hw] at e₂
  have hz : energy (shift X.wt d t) + energy (shift X.wt d (-t)) =
      2 * energy X.wt + 2 * t ^ 2 * energy d := by
    unfold energy
    rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    unfold shift
    ring
  intro e
  by_contra hn
  have hd : 0 < energy d := lt_of_lt_of_le (sq_pos_of_ne_zero hn)
    (single_le_sum (f := fun j => d j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ e))
  have ht' : 0 < 2 * t ^ 2 * energy d := by positivity
  linarith only [e₁,e₂,hz,ht']

namespace Column

/-- A triangle is worth two, every other column one. -/
def points : Column inst → ℕ
  | .inl _ => 1
  | .inr _ => 2

theorem price_eq (d : Column inst) : price d = (points d : ℝ) := by cases d <;> simp [price,points]

def hits (U : Finset I) (d : Column inst) := (d.items ∩ U).card

/-- Excess charges per unit weight. For pairs and triangles this is the
indicator of a full hit. For a larger vertex it is the number of hits minus one,
truncated at zero. -/
def rebate (U : Finset I) (d : Column inst) : ℝ := ↑(hits U d - points d)

theorem full (d : Column inst) (h : d.items ⊆ U) :
    rebate U d = ↑(d.items.card - points d) := by
  rw [rebate,hits,inter_eq_left.mpr h]

theorem inc_sum (U : Finset I) (d : Column inst) : ∑ i ∈ U, inc i d = (hits U d : ℝ) := by
  simp [inc,hits,inter_comm]

end Column

theorem family_pair (t : Family A q K) (hc : K.card = 2) :
    ∃ v ∈ A.V, v.player = q ∧ v.items = K := by
  obtain ⟨a,b,hn,rfl⟩ := card_eq_two.mp hc
  obtain ⟨v,hv,hp,tv⟩ := t a (by simp) b (by simp) hn
  exact ⟨v,hv,hp,tv.eq⟩

theorem State.Batch.keep (h : Batch A B n U) (hv : v ∈ A.V)
    (hd : ∀ i ∈ v.items, i ∉ U) : v ∈ B.V := by
  by_contra hn
  obtain ⟨i,hi,hu⟩ := h.hit v hv hn
  exact hd _ hi hu

theorem State.Batch.family (h : Batch A B n U) (t : Family A q K) :
    Family B q (K \ U) := by
  intro a ha b hb hn
  obtain ⟨v,hv,hp,tv⟩ := t a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 hn
  refine ⟨v,h.keep hv ?_,hp,tv⟩
  intro i hi
  rcases tv.mem.mp hi with rfl|rfl
  · exact (mem_sdiff.mp ha).2
  exact (mem_sdiff.mp hb).2

private theorem replacement (h : Batch A B n U) (d : Column inst) :
    ∃ e : Column inst, Live A d → hits U d < points d →
      Live B e ∧ e.items ⊆ d.items ∧ e.points + hits U d = d.points := by
  by_cases hd : Live A d ∧ hits U d < points d
  · have hc := hd.2
    have hl := hd.1
    cases d with
    | inl v =>
      change (v.items ∩ U).card < 1 at hc
      have he := card_eq_zero.mp (show (v.items ∩ U).card = 0 by omega)
      refine ⟨.inl v,fun _ _ => ⟨⟨h.keep hl.1 ?_,hl.2⟩,Subset.rfl,?_⟩⟩
      · exact fun _ hi hu => notMem_empty _ (he ▸ mem_inter.mpr ⟨hi,hu⟩)
      simp [hits,items,he]
    | inr t =>
      change (t.2 ∩ U).card < 2 at hc
      have ht := h.family hl.1
      have hk := card_sdiff_add_card_inter t.2 U
      have hh : t.2.card = 3 := hl.2
      by_cases hz : (t.2 ∩ U).card = 0
      · refine ⟨.inr (t.1,t.2 \ U),fun _ _ => ⟨⟨ht,by dsimp; omega⟩,sdiff_subset,?_⟩⟩
        simp [hits,items,hz,points]
      obtain ⟨v,hv,_,he⟩ := family_pair ht (by omega)
      have hv' : v.items.card = 2 := by rw [he]; omega
      refine ⟨.inl v,fun _ _ => ⟨⟨hv,hv'.ge,by omega⟩,by rw [items,he]; exact sdiff_subset,?_⟩⟩
      simp only [points,hits,items]
      omega
  exact ⟨d,fun hl hc => (hd ⟨hl,hc⟩).elim⟩

namespace Packing
variable (X : Packing A)

def savings (U : Finset I) := ∑ d, rebate U d * X.wt d

theorem save_nn (U : Finset I) (d : Column inst) : 0 ≤ rebate U d * X.wt d :=
  mul_nonneg (Nat.cast_nonneg _) (X.nn d)

theorem savings_nn (U : Finset I) : 0 ≤ X.savings U := sum_nonneg fun _ _ => X.save_nn _ _

theorem charged (U : Finset I) : ∑ d, (hits U d : ℝ) * X.wt d ≤ mass (dynCap A) U := by
  have h := sum_le_sum (s := U) (fun i _ => X.feasible i)
  unfold load at h
  rw [sum_comm] at h
  simpa only [← sum_mul,inc_sum,mass] using h

end Packing

/-- Transfer weights, aggregating all triangles shortened to the same pair. -/
theorem batch_loss (h : Batch A B n U) (X : Packing A) :
    ∃ Y : Packing B, X.val - Y.val ≤ mass (dynCap A) U - X.savings U := by
  classical
  choose g hg using replacement h
  let s := X.support.filter fun d => hits U d < points d
  have good (d) (hd : d ∈ s) := hg d (X.valid (mem_filter.mp hd).1) (mem_filter.mp hd).2
  let y (e : Column inst) := ∑ d ∈ s, if g d = e then X.wt d else 0
  have eq (f : Column inst → ℝ) :
      ∑ e, f e * y e = ∑ d ∈ s, f (g d) * X.wt d := by
    simp only [y,mul_sum]
    rw [sum_comm]
    simp [mul_ite]
  have hl (e) (he : 0 < y e) : Live B e := by
    by_contra hn
    apply he.ne'
    exact sum_eq_zero fun d hd => ite_eq_right (fun hh : g d = e => hn (hh ▸ (good d hd).1))
  have hf (i : I) : load y i ≤ dynCap B i := by
    rw [load,eq]
    refine le_trans ?_ ((X.feasible i).trans (cap_mono h.run.sub i))
    refine (sum_le_sum (g := fun d => inc i d * X.wt d) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ s) ?_)
    · intro d hd
      apply mul_le_mul_of_nonneg_right _ (X.nn d)
      unfold inc
      split
      · rename_i hi
        rw [ite_eq_left ((good d hd).2.1 hi)]
      split <;> norm_num
    intro d _ _
    exact mul_nonneg (by unfold inc; split <;> norm_num) (X.nn d)
  let Y : Packing B := ⟨y,fun _ => sum_nonneg fun d _ => by split; exact X.nn d; exact le_rfl,hl,hf⟩
  have hy : Y.val = ∑ d, ((points d - hits U d : ℕ) : ℝ) * X.wt d := by
    refine (eq price).trans ?_
    rw [← X.sum_support (fun d => ↑(points d - hits U d))]
    refine (sum_congr rfl fun d hd => ?_).trans (sum_subset (filter_subset _ _) ?_)
    · rw [price_eq,← (good d hd).2.2,Nat.add_sub_cancel]
    intro d hd hn
    have hh := le_of_not_gt (fun he => hn (mem_filter.mpr ⟨hd,he⟩))
    rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero,zero_mul]
  have hbal : X.val - Y.val + X.savings U = ∑ d, (hits U d : ℝ) * X.wt d := by
    rw [hy,Packing.val,objective,Packing.savings,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    rw [price_eq,rebate,← sub_mul,← add_mul]
    congr 1
    rcases le_total (hits U d) (points d) with he|he
    · rw [Nat.cast_sub he,Nat.sub_eq_zero_of_le he,Nat.cast_zero]; ring
    rw [Nat.sub_eq_zero_of_le he,Nat.cast_zero,Nat.cast_sub he]; ring
  exact ⟨Y,le_sub_iff_add_le.mpr (hbal.trans_le (X.charged U))⟩

theorem optimal_batch_loss (h : Batch A B n U) (X : Packing A) {Y : Packing B} (hy : Y.Optimal) :
    X.val - Y.val ≤ mass (dynCap A) U - X.savings U := by
  obtain ⟨W,hw⟩ := batch_loss h X
  exact (sub_le_sub_left (hy W) _).trans hw

variable {X : Packing A} {r : P}

def Tri (A : State inst) (q : P) (K : Finset I) := Family A q K ∧ K.card = 3

def Face (q : P) (K : Finset I) (v : Bundle inst 1) :=
  v.player = q ∧ v.items ⊆ K ∧ v.items.card = 2

omit [Fintype I] in
theorem cut_three (hc : K.card = 3) (hi : i ∈ K) :
    ∃ a b, i ≠ a ∧ i ≠ b ∧ a ≠ b ∧ K = {i,a,b} := by
  obtain ⟨a,b,hab,h⟩ := card_eq_two.mp (show (K.erase i).card = 2 by
    rw [card_erase_of_mem hi,hc])
  have hn := notMem_erase i K
  rw [h] at hn
  exact ⟨a,b,fun e => hn (by simp [e]),fun e => hn (by simp [e]),hab,
    by rw [← h,insert_erase hi]⟩

/-- In an exceptional triangle the other two items are unit items. -/
theorem Tri.unique_nonunit (t : Tri A q K) (h : TerminalValues A) (hi : i ∈ K)
    (hx : NonunitItem A i) :
    1/3 < dynCap A i ∧ dynCap A i < 2/3 ∧
      ∀ j ∈ K, j ≠ i → 2/3 < inst.val j ∧ ¬ NonunitItem A j ∧ dynCap A j = 1 := by
  obtain ⟨v,hv,hc,he⟩ := hx
  have hh := (h.larger q K t.1 t.2 v hv hc i he hi).2 i he
  rw [cap_large hv hc he]
  refine ⟨hh.1,hh.2,fun j hj hn => ?_⟩
  have hs := (h.triangle q K t.1 t.2).1 {j,i}
    (insert_subset hj (singleton_subset_iff.mpr hi)) (card_pair hn)
  rw [mass_pair _ hn] at hs
  have hl : 2/3 < inst.val j := by linarith only [hs,hh.2]
  have hu : ¬ NonunitItem A j := by
    rintro ⟨w,hw,hw',hj'⟩
    exact hl.asymm ((h.larger q K t.1 t.2 w hw hw' j hj' hj).2 j hj').2
  exact ⟨hl,hu,ite_eq_right hu⟩

theorem Pair.subset (tv : Pair v i j) (hi : i ∈ K) (hj : j ∈ K) : v.items ⊆ K :=
  tv.eq ▸ insert_subset hi (singleton_subset_iff.mpr hj)

theorem Packing.save (X : Packing A) {d : Column inst} (hd : d.items ⊆ U)
    (hc : d.items.card = d.points + 1) : X.wt d ≤ X.savings U := by
  have h := single_le_sum (s := univ) (fun e _ => X.save_nn U e) (mem_univ d)
  rw [full d hd,hc,Nat.add_sub_cancel_left,Nat.cast_one,one_mul] at h
  exact h

theorem Packing.save_two (X : Packing A) {d e : Column inst} (hne : d ≠ e)
    (hd : d.items ⊆ U) (hc : d.items.card = d.points + 1)
    (he : e.items ⊆ U) (m : ℕ) (hm : e.items.card = e.points + m) :
    X.wt d + m * X.wt e ≤ X.savings U := by
  have h := sum_le_sum_of_subset_of_nonneg (f := fun a => rebate U a * X.wt a)
    (subset_univ {d,e}) (fun a _ _ => X.save_nn U a)
  rw [sum_pair hne,full d hd,hc,Nat.add_sub_cancel_left,Nat.cast_one,one_mul,full e he,
    hm,Nat.add_sub_cancel_left] at h
  exact h

theorem Packing.save_pair (X : Packing A) {d e : Column inst} (hne : d ≠ e)
    (hd : d.items ⊆ U) (hc : d.items.card = d.points + 1)
    (he : e.items ⊆ U) (hm : e.items.card = e.points + 1) :
    X.wt d + X.wt e ≤ X.savings U := by
  simpa using X.save_two hne hd hc he 1 hm

/-- All tests start at the same reduced state with the same packing. -/
structure NoPay (Z : StoppedState inst Q (f p inst)) (X : Packing A) : Prop where
  sub : State.Sub Z.A A
  blast : ∀ v w, A.Adj v w → ∃ B, Blast A B v w
  over : ∀ {B n U}, Batch A B n U → 0 < n →
    13 / 6 * n + X.savings U < mass (dynCap A) U

namespace NoPay
variable (H : NoPay Z X)
include H

theorem costly (h : Batch A B n U) (hn : 0 < n) :
    13 / 6 * n < mass (dynCap A) U :=
  lt_of_le_of_lt (le_add_of_nonneg_right (X.savings_nn U)) (H.over h hn)

/-- A neighbor touching an already paid item would cost at most one extra.
This also rules out every omission. -/
theorem through (h : Batch A B n U) (hc : mass (dynCap A) U ≤ 1 + 2 * n)
    (hi : i ∈ U) (hv : v ∈ B.V) (tv : Pair v i j) :
    ∃ C w, Shot B C v w ∧ j ∈ w.items ∧ Disjoint U w.items ∧
      Batch A C (n+1) (U ∪ w.items) := by
  obtain ⟨C,w,e,he⟩ := Z.direction (fHalf p inst).rates (H.sub.trans h.run.sub) hv tv
  have hw := h.run.sub.verts e.adj.right
  have hs (k : Batch A C (n+1) (U ∪ w.items)) : Disjoint U w.items := by
    apply disjoint_left.mpr
    intro x hx hx'
    have h' := H.costly k (by omega)
    rw [Nat.cast_add,Nat.cast_one] at h'
    linarith only [h',hc,(cap_nn A).shared hx hx',cap_add hw hx']
  rcases he with ⟨hj,_⟩|⟨hw',_,hk⟩
  · have k := h.trans e.batch
    rw [tv.union hj,union_insert,insert_eq_of_mem (mem_union_left _ hi)] at k
    exact ⟨C,w,e,hj,hs k,k⟩
  exact (disjoint_left.mp (hs (h.trans hk)) hi hw').elim

omit H in
theorem start (A : State inst) (i : I) : Batch A A 0 {i} :=
  ⟨.refl _,fun _ hv hn => (hn hv).elim⟩

theorem first (hv : v ∈ A.V) (tv : Pair v i j) :
    ∃ B w, Shot A B v w ∧ j ∈ w.items ∧ i ∉ w.items ∧ Batch A B 1 (insert i w.items) := by
  obtain ⟨B,w,e,hj,hd,h⟩ := H.through (start A i) (by simpa using cap_le A i)
    (mem_singleton_self _) hv tv
  rw [singleton_union] at h
  exact ⟨B,w,e,hj,disjoint_left.mp hd (mem_singleton_self _),h⟩

omit H in
theorem keep_ray (e : Shot B C v w) (hu : u ∈ B.V) (ha : ¬ B.Adj v u)
    (tu : Pair u i k) (hj : j ∈ w.items) (hv : j ∈ v.items)
    (hi : i ∉ w.items) (hk : k ∉ w.items) : u ∈ C.V := by
  have hd : ∀ x ∈ u.items, x ∉ w.items := by
    intro x hx
    rcases tu.mem.mp hx with rfl|rfl
    · exact hi
    exact hk
  refine e.survive hu (fun h => hd _ (h.symm ▸ hv) hj)
    (fun h => hi (h ▸ tu.left)) ha ?_
  intro h
  obtain ⟨x,hx,hw⟩ := h.symm.meet
  exact hd x hx hw

/-- Complete all uncovered spokes. The count m is the number of actual
explosions, including those already made in the initial batch. -/
theorem spokes (R : Bundle inst 1 → Prop)
    (free : ∀ v w, R v → R w → ¬ A.Adj v w)
    (h : Batch A B n U) (hc : mass (dynCap A) U ≤ 1 + 2 * n) (hi : i ∈ U)
    (rays : ∀ j ∈ D, j ∉ U → ∃ v ∈ B.V, R v ∧ Pair v i j) :
    ∃ C m S, Batch A C m S ∧ U ⊆ S ∧ D ⊆ S ∧ n ≤ m ∧ (¬D ⊆ U → n < m) ∧
      mass (dynCap A) S ≤ mass (dynCap A) U + 2 * ((m : ℝ) - n) := by
  induction D using Finset.induction_on generalizing B n U with
  | empty => exact ⟨B,n,U,h,Subset.rfl,empty_subset _,le_rfl,fun hn =>
      (hn (empty_subset _)).elim,by simp⟩
  | @insert j D _ ih =>
    by_cases hj : j ∈ U
    · obtain ⟨C,m,S,k,hU,hs,hm,hlt,hc'⟩ := ih h hc hi
        (fun x hx => rays x (mem_insert_of_mem hx))
      exact ⟨C,m,S,k,hU,insert_subset (hU hj) hs,hm,
        fun hn => hlt (fun he => hn (insert_subset hj he)),hc'⟩
    obtain ⟨v,hv,hr,tv⟩ := rays _ (mem_insert_self _ _) hj
    obtain ⟨C,w,e,hw,hd,k⟩ := H.through h hc hi hv tv
    have hb : mass (dynCap A) (U ∪ w.items) ≤ mass (dynCap A) U + 2 :=
      ((cap_nn A).union _ _).trans
        (add_le_add le_rfl (cap_two (h.run.sub.verts e.adj.right)))
    have hc' : mass (dynCap A) (U ∪ w.items) ≤ 1 + 2 * (↑(n+1 : ℕ) : ℝ) := by
      push_cast
      linarith only [hc,hb]
    have hh (x) (hx : x ∈ D) (hn : x ∉ U ∪ w.items) :
        ∃ u ∈ C.V, R u ∧ Pair u i x := by
      obtain ⟨u,hu,hu',tu⟩ := rays x (mem_insert_of_mem hx) (fun h' => hn (mem_union_left _ h'))
      exact ⟨u,keep_ray e hu (fun a => free v u hr hu' (h.run.sub.adj a)) tu hw tv.right
        (disjoint_left.mp hd hi) (fun h' => hn (mem_union_right _ h')),hu',tu⟩
    obtain ⟨E,m,S,b,hU,hs,hm,_,he⟩ := ih k hc' (mem_union_left _ hi) hh
    refine ⟨E,m,S,b,subset_union_left.trans hU,insert_subset (hU (mem_union_right _ hw)) hs,
      by omega,fun _ => by omega,?_⟩
    push_cast at he
    linarith only [hb,he]

/-- Counting actual explosions gives the threshold 1 - n/6, so a
sixth explosion would pay even with no savings. -/
theorem spoke_savings (h : Batch A B n U) (hn : 0 < n)
    (hc : mass (dynCap A) U ≤ 1 + 2 * n) :
    (1 + 2 * n - mass (dynCap A) U) + X.savings U < 1 - n/6 ∧ n < 6 := by
  have he := H.over h hn
  refine ⟨by linarith only [he],?_⟩
  have h6 : (n : ℝ) < 6 := by linarith only [he,hc,X.savings_nn U]
  exact_mod_cast h6

theorem pair (hv : v ∈ A.V) (tv : Pair v i j) :
    X.wt (.inl v) < dynCap A i + dynCap A j - 7/6 := by
  obtain ⟨B,w,e,hj,_,h⟩ := H.first hv tv
  have he := H.over h (by decide)
  rw [Nat.cast_one] at he
  have hs := X.save (d := .inl v) (tv.subset (mem_insert_self _ _)
    (mem_insert_of_mem hj)) tv.card
  linarith only [he,hs,(cap_nn A).insert i w.items,cap_add e.adj.right hj]

theorem pairs (hv : v ∈ A.V) (tv : Pair v i j) (hu : u ∈ A.V) (tu : Pair u i k)
    (hne : j ≠ k) :
    X.wt (.inl v) + X.wt (.inl u) < dynCap A i - 1/6 ∧
    (1/3 ≤ X.wt (.inl v) + X.wt (.inl u) ∨ dynCap A j = 1 ∨ dynCap A k = 1 →
      X.wt (.inl v) + X.wt (.inl u) < dynCap A i + dynCap A j + dynCap A k - 13/6) := by
  have hn : v ≠ u := by
    rintro rfl
    exact (tu.mem.mp tv.right).elim tv.ne.symm hne
  have save {S} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) :=
    X.save_pair (d := .inl v) (e := .inl u) (mt Sum.inl.inj hn) (tv.subset hi hj) tv.card
      (tu.subset hi hk) tu.card
  suffices h : X.wt (.inl v) + X.wt (.inl u) < dynCap A i + dynCap A j + dynCap A k - 13/6 ∨
      (X.wt (.inl v) + X.wt (.inl u) < dynCap A i - 2/3 ∧ dynCap A j < 1 ∧ dynCap A k < 1) by
    rcases h with h|⟨h,hj,hk⟩
    · exact ⟨by linarith only [h,cap_le A j,cap_le A k],fun _ => h⟩
    exact ⟨by linarith only [h],fun h' => by
      rcases h' with h'|h'|h' <;> linarith only [h',h,hj,hk,cap_le A i]⟩
  by_cases ha : A.Adj v u
  · obtain ⟨B,b⟩ := H.blast v u ha
    have he := H.over b.batch (by decide)
    rw [Nat.cast_one] at he
    have hs := save (mem_union_left u.items tv.left) (mem_union_left _ tv.right)
      (mem_union_right _ tu.right)
    have hm := (cap_nn A).shared tv.left tu.left
    rw [tv.sum,tu.sum] at hm
    left
    linarith only [he,hs,hm]
  obtain ⟨B,w,e,hj,hi,h⟩ := H.first hv tv
  have hm := (cap_nn A).insert i w.items
  have hw := cap_add e.adj.right hj
  by_cases hk : k ∈ w.items
  · have he := H.over h (by decide)
    rw [Nat.cast_one] at he
    have hs := save (mem_insert_self i w.items) (mem_insert_of_mem hj) (mem_insert_of_mem hk)
    by_cases hc : 3 ≤ w.items.card
    · right
      refine ⟨by linarith only [he,hs,hm,cap_lt e.adj.right hc],?_⟩
      rw [cap_large e.adj.right hc hj,cap_large e.adj.right hc hk]
      exact ⟨w.item_lt (by omega) hj,w.item_lt (by omega) hk⟩
    have hs' : {j,k} ⊆ w.items := insert_subset hj (singleton_subset_iff.mpr hk)
    have he' := eq_of_subset_of_card_le hs' (by rw [card_pair hne]; omega)
    rw [← he',mass_pair _ hne] at hm
    rw [← he'] at he hs
    left
    linarith only [he,hs,hm]
  have hu' := keep_ray e hu ha tu hj tv.right hi hk
  obtain ⟨C,z,f,hk',_,b⟩ := H.through h
    (by norm_num; linarith only [hm,hw,cap_le A i,cap_le A j]) (mem_insert_self _ _) hu' tu
  have he := H.over b (by decide)
  push_cast at he
  have hs := save (mem_union_left z.items (mem_insert_self i w.items))
    (mem_union_left _ (mem_insert_of_mem hj)) (mem_union_right _ hk')
  left
  linarith only [he,hs,hm,hw,(cap_nn A).union (insert i w.items) z.items,
    cap_add (h.run.sub.verts f.adj.right) hk']

theorem opposite (t : Tri A q K) (fv : Face q K v) (e : Shot A B v w)
    (hi : i ∈ v.items) (hw : i ∈ w.items) :
    ∃ u ∈ B.V, u.items = K.erase i := by
  obtain ⟨a,ta⟩ := pair_of_two fv.2.2 hi
  have tf := Z.discard (fHalf p inst).rates H.sub t.1 fv.1 (fv.2.1 ta.right)
    (fv.2.1 hi) ta.symm e hw
  obtain ⟨u,hu,_,he⟩ := family_pair tf (by rw [card_erase_of_mem (fv.2.1 hi),t.2])
  exact ⟨u,hu,he⟩

/-- Explode a prescribed conflict and then the opposite pair. -/
theorem conflict (t : Tri A q K) (fv : Face q K v) (e : A.Adj v w)
    (hi : i ∈ v.items) (hw : i ∈ w.items) :
    ∃ C S, Batch A C 2 S ∧ K ⊆ S ∧ w.items ⊆ S ∧
      mass (dynCap A) S ≤ mass (dynCap A) w.items + mass (dynCap A) (K.erase i) + 1 := by
  obtain ⟨B,h⟩ := H.blast v w e
  obtain ⟨u,hu,he⟩ := H.opposite t fv h.shot hi hw
  obtain ⟨C,z,f⟩ := force hu
  have hk := h.batch.trans f.batch
  have his := fv.2.1 hi
  have hsub : v.items ⊆ w.items ∪ u.items := by
    rw [he]
    intro x hx
    by_cases hn : x = i
    · exact mem_union_left _ (hn.symm ▸ hw)
    exact mem_union_right _ (mem_erase.mpr ⟨hn,fv.2.1 hx⟩)
  rw [← union_assoc,union_assoc v.items,union_eq_right.mpr hsub] at hk
  refine ⟨C,_,hk,?_,subset_union_left.trans subset_union_left,?_⟩
  · rw [← insert_erase his,← he]
    exact (insert_subset (mem_union_left _ hw) subset_union_right).trans subset_union_left
  obtain ⟨j,hj,hz⟩ := f.adj.meet
  rw [← he]
  linarith only [(cap_nn A).union w.items u.items,
    (cap_nn A).shared (mem_union_right w.items hj) hz,cap_add (h.sub.verts f.adj.right) hz]

theorem tri_batch (t : Tri A q K) :
    ∃ C S, Batch A C 2 S ∧ K ⊆ S ∧ mass (dynCap A) S ≤ mass (dynCap A) K + 2 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < K.card by rw [t.2]; decide)
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := cut_three t.2 hi
  obtain ⟨v,hv,hp,tv⟩ := t.1 i hi a (by simp) ha
  obtain ⟨B,w,e,hwa,_,h⟩ := H.first hv tv
  have tf := Z.discard (fHalf p inst).rates H.sub t.1 hp hi (by simp) tv e hwa
  obtain ⟨u,hu,_,tu⟩ := tf i (by simp [ha]) b (by simp [hab.symm]) hb
  have hm := (cap_nn A).insert i w.items
  have hw := cap_add e.adj.right hwa
  obtain ⟨C,z,f,hz,_,k⟩ := H.through h
    (by norm_num; linarith only [hm,hw,cap_le A i,cap_le A a]) (mem_insert_self _ _) hu tu
  refine ⟨C,_,k,by simp [insert_subset_iff,hwa,hz],?_⟩
  have hK : mass (dynCap A) {i,a,b} = dynCap A i + (dynCap A a + dynCap A b) := by
    simp [mass,ha,hb,hab]
  linarith only [hm,hw,hK,(cap_nn A).union (insert i w.items) z.items,
    cap_add (h.run.sub.verts f.adj.right) hz]

theorem triangle (t : Tri A q K) :
    X.wt (.inr (q,K)) + (∑ x ∈ K, (1 - dynCap A x)) < 2/3 := by
  obtain ⟨C,S,h,hs,hm⟩ := H.tri_batch t
  have he := H.over h (by decide)
  norm_num at he
  have hb := X.save (d := .inr (q,K)) hs t.2
  rw [sum_sub_distrib,sum_const,t.2,nsmul_eq_mul]
  unfold mass at hm he
  norm_num
  linarith only [hm,he,hb]

theorem tri_lt (t : Tri A q K) : X.wt (.inr (q,K)) < 2/3 := by
  have hn : 0 ≤ ∑ x ∈ K, (1 - dynCap A x) :=
    sum_nonneg fun x _ => sub_nonneg.mpr (cap_le A x)
  linarith only [H.triangle t,hn]

private theorem start_spokes (R : Bundle inst 1 → Prop)
    (free : ∀ v w, R v → R w → ¬ A.Adj v w)
    (hv : v ∈ A.V) (tv : Pair v i j) (rv : R v)
    (rays : ∀ a ∈ D, a ≠ i → ∃ u ∈ A.V, R u ∧ Pair u i a)
    (miss : ∀ w, A.Adj v w → j ∈ w.items → ¬ D ⊆ insert i w.items) :
    ∃ C m S, Batch A C m S ∧ D ⊆ S ∧ v.items ⊆ S ∧ 2 ≤ m ∧
      mass (dynCap A) S ≤ dynCap A i + dynCap A j - 1 + 2 * m := by
  obtain ⟨B,w,e,hj,hi,h⟩ := H.first hv tv
  have hm := (cap_nn A).insert i w.items
  have hw := cap_add e.adj.right hj
  have hc : mass (dynCap A) (insert i w.items) ≤ 1 + 2 * (↑(1 : ℕ) : ℝ) := by
    rw [Nat.cast_one]
    linarith only [hm,hw,cap_le A i,cap_le A j]
  have hr (x) (hx : x ∈ D) (hn : x ∉ insert i w.items) : ∃ u ∈ B.V, R u ∧ Pair u i x := by
    obtain ⟨u,hu,r,tu⟩ := rays x hx (fun he => hn (mem_insert.mpr (.inl he)))
    exact ⟨u,keep_ray e hu (free v u rv r) tu hj tv.right hi
      (fun he => hn (mem_insert_of_mem he)),r,tu⟩
  obtain ⟨C,m,S,b,hs,hd,_,hlt,hc'⟩ := H.spokes R free h hc (mem_insert_self _ _) hr
  refine ⟨C,m,S,b,hd,tv.subset (hs (mem_insert_self _ _)) (hs (mem_insert_of_mem hj)),
    hlt (miss w e.adj hj),?_⟩
  rw [Nat.cast_one] at hc'
  linarith only [hc',hm,hw]

theorem tri_pair (t : Tri A q K) (hi : i ∈ K) (hv : v ∈ A.V) (tv : Pair v i j) :
    X.wt (.inr (q,K)) + X.wt (.inl v) < dynCap A i + dynCap A j - 4/3 := by
  have pay {B S} (h : Batch A B 2 S) (hs : K ⊆ S) (hs' : v.items ⊆ S)
      (hc : mass (dynCap A) S ≤ dynCap A i + dynCap A j + 3) :
      X.wt (.inr (q,K)) + X.wt (.inl v) < dynCap A i + dynCap A j - 4/3 := by
    have he := H.over h (by decide)
    rw [Nat.cast_ofNat] at he
    have he' := X.save_pair (d := .inr (q,K)) (e := .inl v) (by simp) hs t.2 hs' tv.card
    linarith only [he,he',hc]
  by_cases hj : j ∈ K
  · obtain ⟨B,S,h,hs,hm⟩ := H.tri_batch t
    have hu := tv.subset hi hj
    apply pay h hs (hu.trans hs)
    have hh := mass_partial hu (by rw [t.2,tv.card]) (fun x _ => cap_le A x)
    rw [tv.sum] at hh
    linarith only [hh,hm]
  by_cases ha : ∃ w, Face q K w ∧ A.Adj w v
  · obtain ⟨w,fw,e⟩ := ha
    have hw := (tv.side e.symm).resolve_right (fun he => hj (fw.2.1 he))
    obtain ⟨C,S,h,hs,hs',hm⟩ := H.conflict t fw e hw tv.left
    apply pay h hs hs'
    have hh := mass_const (A := K.erase i) (fun x _ => cap_le A x)
    rw [card_erase_of_mem hi,t.2] at hh
    norm_num at hh
    rw [tv.sum] at hm
    linarith only [hh,hm]
  let R (w : Bundle inst 1) := w = v ∨ Face q K w
  have free : ∀ u w, R u → R w → ¬ A.Adj u w := by
    rintro u w (rfl|hu) (rfl|hw) e
    · exact e.labels rfl
    · exact ha ⟨w,hw,e.symm⟩
    · exact ha ⟨u,hu,e⟩
    exact e.labels (hu.1.trans hw.1.symm)
  have rays (x) (hx : x ∈ K) (hn : x ≠ i) : ∃ u ∈ A.V, R u ∧ Pair u i x := by
    obtain ⟨u,hu,hp,tu⟩ := t.1 i hi x hx hn.symm
    exact ⟨u,hu,.inr ⟨hp,tu.subset hi hx,tu.card⟩,tu⟩
  have miss (w) (_ : A.Adj v w) (hw : j ∈ w.items) (hs : K ⊆ insert i w.items) : False := by
    obtain ⟨u,_,_,he⟩ := family_pair (t.1.sub (erase_subset i K)) (by rw [card_erase_of_mem hi,t.2])
    have hu : u.items ⊆ w.items := by
      rw [he]
      exact fun x hx => (mem_insert.mp (hs (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
    exact hj ((he ▸ (w.eq_of_ge hu u.one ▸ hw) : j ∈ K.erase i) |> mem_erase.mp).2
  obtain ⟨C,m,S,h,hs,hs',hm,hc⟩ := H.start_spokes R free hv tv (.inl rfl) rays miss
  have he := H.over h (by omega)
  have he' := X.save_pair (d := .inr (q,K)) (e := .inl v) (by simp) hs t.2 hs' tv.card
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  linarith only [he,he',h2,hc]

private theorem two_conflict (t : Tri A q K) (s : Tri A r T)
    (fv : Face q K v) (fw : Face r T w) (e : A.Adj v w) (hi : i ∈ K) :
    ∃ C m S, Batch A C m S ∧ K ⊆ S ∧ T ⊆ S ∧ 2 ≤ m ∧
      mass (dynCap A) S ≤ dynCap A i + 2 * m := by
  obtain ⟨a,hv,hw⟩ := e.meet
  obtain ⟨b,tv⟩ := pair_of_two fv.2.2 hv
  obtain ⟨x,tw⟩ := pair_of_two fw.2.2 hw
  obtain ⟨B,h⟩ := H.blast v w e
  obtain ⟨u,hu,eu⟩ := H.opposite t fv h.shot hv hw
  have h' : Blast A B w v := by
    refine ⟨e.symm,fun z => ?_,h.edges,h.le⟩
    rw [h.verts]
    tauto
  obtain ⟨z,hz,ez⟩ := H.opposite s fw h'.shot hw hv
  have hb : b ∈ u.items := eu.symm ▸ mem_erase.mpr ⟨tv.ne.symm,fv.2.1 tv.right⟩
  have hx : x ∈ z.items := ez.symm ▸ mem_erase.mpr ⟨tw.ne.symm,fw.2.1 tw.right⟩
  obtain ⟨c,tu⟩ := pair_of_two (by rw [eu,card_erase_of_mem (fv.2.1 hv),t.2]) hb
  obtain ⟨y,tz⟩ := pair_of_two (by rw [ez,card_erase_of_mem (fw.2.1 hw),s.2]) hx
  let U := v.items ∪ w.items
  have ha : a ∈ U := mem_union_left _ hv
  have hb' : b ∈ U := mem_union_left _ tv.right
  have hx' : x ∈ U := mem_union_right _ tw.right
  have hk : K ⊆ insert c U := by
    rw [← insert_erase (fv.2.1 hv),← eu,tu.eq]
    simp [insert_subset_iff,ha,hb']
  have ht : T ⊆ insert y U := by
    rw [← insert_erase (fw.2.1 hw),← ez,tz.eq]
    simp [insert_subset_iff,ha,hx']
  have hm : mass (dynCap A) U ≤ dynCap A a + dynCap A b + dynCap A x := by
    have hf := (cap_nn A).shared hv hw
    rw [tv.sum,tw.sum] at hf
    unfold U
    linarith only [hf]
  have hc : mass (dynCap A) U ≤ 1 + 2 * (↑(1 : ℕ) : ℝ) := by
    rw [Nat.cast_one]
    linarith only [hm,cap_le A a,cap_le A b,cap_le A x]
  obtain ⟨C,l,f,hl,hd,k⟩ := H.through h.batch hc hb' hu tu
  have hs : K ⊆ U ∪ l.items := hk.trans (insert_subset (mem_union_right _ hl) subset_union_left)
  have h2 : mass (dynCap A) (U ∪ l.items) ≤ dynCap A i + 4 := by
    have hh := cap_add (h.sub.verts f.adj.right) hl
    have he : i = a ∨ i = b ∨ i = c := by
      rw [← insert_erase (fv.2.1 hv),← eu,tu.eq] at hi
      simpa using hi
    rcases he with he|he|he <;> rw [he] <;>
      linarith only [hm,hh,(cap_nn A).union U l.items,cap_le A a,cap_le A b,cap_le A x,cap_le A c]
  by_cases hy : y ∈ U ∪ l.items
  · exact ⟨C,2,_,k,hs,ht.trans (insert_subset hy subset_union_left),le_rfl,by
      rw [Nat.cast_ofNat]; linarith only [h2]⟩
  have hf : ¬ B.Adj u z := by
    intro he
    obtain ⟨d,hdu,hdz⟩ := he.meet
    rcases tu.mem.mp hdu with rfl|rfl
    · exact Z.restriction (fHalf p inst).rates H.sub (s.1.up H.sub) fw.1 fw.2.1 e.symm
        hw hv fw.2.2 _ (mem_erase.mp (ez ▸ hdz)).2 tv.ne.symm tv.right
    rcases tz.mem.mp hdz with hdx|hdy
    · exact Z.restriction (fHalf p inst).rates H.sub (t.1.up H.sub) fv.1 fv.2.1 e
        hv hw fv.2.2 _ (mem_erase.mp (eu ▸ tu.right)).2 (hdx ▸ tw.ne.symm) (hdx.symm ▸ tw.right)
    exact hy (mem_union_right _ (hdy ▸ hl))
  have hz' := keep_ray f hz hf tz hl tu.right (disjoint_left.mp hd hx')
    (fun hn => hy (mem_union_right _ hn))
  obtain ⟨E,o,g,ho,_,b'⟩ := H.through k (by push_cast; linarith only [h2,cap_le A i])
    (mem_union_left _ hx') hz' tz
  refine ⟨E,3,_,b',hs.trans subset_union_left,
    ht.trans (insert_subset (mem_union_right _ ho) (subset_union_left.trans subset_union_left)),
    by decide,?_⟩
  rw [Nat.cast_ofNat]
  linarith only [h2,(cap_nn A).union (U ∪ l.items) o.items,cap_two (k.run.sub.verts g.adj.right)]

theorem triangles (t : Tri A q K) (s : Tri A r T) (hi : i ∈ K) (hj : i ∈ T)
    (hne : (q,K) ≠ (r,T)) :
    X.wt (.inr (q,K)) + X.wt (.inr (r,T)) < 2/3 ∧
    X.wt (.inr (q,K)) + X.wt (.inr (r,T)) < dynCap A i - 1/3 := by
  suffices h : ∃ C m S, Batch A C m S ∧ K ⊆ S ∧ T ⊆ S ∧ 2 ≤ m ∧
      mass (dynCap A) S ≤ dynCap A i + 2 * m by
    obtain ⟨C,m,S,h,hs,ht,hm,hc⟩ := h
    have he := H.over h (by omega)
    have he' := X.save_pair (d := .inr (q,K)) (e := .inr (r,T)) (mt Sum.inr.inj hne)
      hs t.2 ht s.2
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    constructor <;> linarith only [he,he',h2,hc,cap_le A i]
  by_cases ha : ∃ v w, Face q K v ∧ Face r T w ∧ A.Adj v w
  · obtain ⟨v,w,fv,fw,e⟩ := ha
    exact H.two_conflict t s fv fw e hi
  let R (v : Bundle inst 1) := Face q K v ∨ Face r T v
  have free : ∀ v w, R v → R w → ¬ A.Adj v w := by
    rintro v w (hv|hv) (hw|hw) e
    · exact e.labels (hv.1.trans hw.1.symm)
    · exact ha ⟨v,w,hv,hw,e⟩
    · exact ha ⟨w,v,hw,hv,e.symm⟩
    exact e.labels (hv.1.trans hw.1.symm)
  have rays (x) (hx : x ∈ K ∪ T) (hn : x ≠ i) : ∃ u ∈ A.V, R u ∧ Pair u i x := by
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨u,hu,hp,tu⟩ := t.1 i hi x hx hn.symm
      exact ⟨u,hu,.inl ⟨hp,tu.subset hi hx,tu.card⟩,tu⟩
    obtain ⟨u,hu,hp,tu⟩ := s.1 i hj x hx hn.symm
    exact ⟨u,hu,.inr ⟨hp,tu.subset hj hx,tu.card⟩,tu⟩
  obtain ⟨a,b,hia,hib,hab,hk⟩ := cut_three t.2 hi
  have hka : a ∈ K := by simp [hk]
  have hkb : b ∈ K := by simp [hk]
  obtain ⟨v,hv,hp,tv⟩ := t.1 i hi a hka hia
  have miss (w) (e : A.Adj v w) (hw : a ∈ w.items) (hs : K ∪ T ⊆ insert i w.items) : False :=
    Z.restriction (fHalf p inst).rates H.sub (t.1.up H.sub) hp (tv.subset hi hka)
      e tv.right hw tv.card b hkb hab.symm
      ((mem_insert.mp (hs (mem_union_left _ hkb))).resolve_left hib.symm)
  obtain ⟨C,m,S,h,hs,_,hm,hc⟩ := H.start_spokes R free hv tv
    (.inl ⟨hp,tv.subset hi hka,tv.card⟩) rays miss
  exact ⟨C,m,S,h,subset_union_left.trans hs,subset_union_right.trans hs,hm,
    by linarith only [hc,cap_le A a]⟩

omit H in
private theorem survives_large (e : Shot A B v w) (hu : u ∈ A.V)
    (hc : 3 ≤ u.items.card) (hv : v.items.card = 2)
    (ha : ¬ A.Adj v u) (hd : Disjoint u.items w.items) : u ∈ B.V := by
  apply e.survive hu _ _ ha
  · exact fun he => (A.sub he.edge).2 hd.symm
  · rintro rfl
    omega
  rintro rfl
  exact u.nonempty.ne_empty (disjoint_self.mp hd)

private theorem must_conflict (t : Tri A q K) (hi : i ∈ K) (hv : v ∈ A.V)
    (hc : 3 ≤ v.items.card) (hiv : i ∈ v.items) :
    ∃ w, Face q K w ∧ A.Adj w v := by
  by_contra hn
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := cut_three t.2 hi
  have hval := (terminal_values Z H.sub).larger q _ t.1 t.2 v hv hc i hiv hi
  have hcap (x) (hx : x ∈ v.items) : dynCap A x < 2/3 := by
    rw [cap_large hv hc hx]
    exact (hval.2 x hx).2
  obtain ⟨u,hu,hp,tu⟩ := t.1 i hi a (by simp) ha
  obtain ⟨B,w,e,hwa,_,h⟩ := H.first hu tu
  have tf := Z.discard (fHalf p inst).rates H.sub t.1 hp hi (by simp) tu e hwa
  obtain ⟨z,hz,hz',tz⟩ := tf i (by simp [ha]) b (by simp [hab.symm]) hb
  have hm := (cap_nn A).insert i w.items
  have hw := cap_two e.adj.right
  obtain ⟨C,l,f,_,_,k⟩ := H.through h
    (by rw [Nat.cast_one]; linarith only [hm,hw,cap_le A i]) (mem_insert_self _ _) hz tz
  have hl := h.run.sub.verts f.adj.right
  have hh := (cap_nn A).union (insert i w.items) l.items
  have he := H.costly k (by decide)
  push_cast at he
  have hd : Disjoint v.items w.items := by
    apply disjoint_left.mpr
    intro x hx hx'
    linarith only [he,hh,hm,hcap i hiv,cap_add e.adj.right hx',hcap x hx,cap_two hl]
  have hd' : Disjoint v.items l.items := by
    apply disjoint_left.mpr
    intro x hx hx'
    linarith only [he,hh,hm,hcap i hiv,cap_add hl hx',hcap x hx,hw]
  have hv' := survives_large e hv hc tu.card
    (fun he' => hn ⟨u,⟨hp,tu.subset hi (by simp),tu.card⟩,he'⟩) hd
  have hv'' := survives_large f hv' hc tz.card
    (fun he' => hn ⟨z,⟨hz',tz.subset hi (by simp),tz.card⟩,h.run.sub.adj he'⟩) hd'
  obtain ⟨E,o,g⟩ := force hv''
  obtain ⟨x,hx,ho⟩ := g.adj.meet
  have hs : insert i w.items ∪ l.items ∪ (v.items ∪ o.items) ⊆
      w.items ∪ l.items ∪ (v.items ∪ o.items) := by
    rw [insert_union,insert_union,insert_eq_of_mem (mem_union_right _ (mem_union_left _ hiv))]
  have h3 := H.costly ((k.trans g.batch).mono hs) (by decide)
  push_cast at h3
  linarith only [h3,(cap_nn A).union (w.items ∪ l.items) (v.items ∪ o.items),
    (cap_nn A).union w.items l.items,hw,cap_two hl,cap_lt hv hc,
    (cap_nn A).shared hx ho,cap_add (k.run.sub.verts g.adj.right) ho]

theorem exceptional (t : Tri A q K) (hi : i ∈ K) (hv : v ∈ A.V)
    (hc : 3 ≤ v.items.card) (hiv : i ∈ v.items) :
    X.wt (.inr (q,K)) + 2 * X.wt (.inl v) < mass inst.val v.items - 4/3 ∧
    mass inst.val v.items - 4/3 ≤ min (dynCap A i - 1/3) (2/3 - dynCap A i) ∧
    min (dynCap A i - 1/3) (2/3 - dynCap A i) ≤ 1/6 := by
  have h3 := ((terminal_values Z H.sub).larger q _ t.1 t.2 v hv hc i hiv hi).1
  obtain ⟨w,fw,e⟩ := H.must_conflict t hi hv hc hiv
  obtain ⟨x,hx,hx'⟩ := e.meet
  obtain ⟨C,S,h,hs,hs',hm⟩ := H.conflict t fw e hx hx'
  have he := H.over h (by decide)
  have hh := X.save_two (d := .inr (q,K)) (e := .inl v) (by simp) hs t.2 hs' 2 h3
  have hb := mass_const (A := K.erase x) (fun j _ => cap_le A j)
  rw [card_erase_of_mem (fw.2.1 hx),t.2] at hb
  norm_num at hb he hh
  rw [cap_mass hv hc] at hm
  refine ⟨by linarith only [he,hh,hb,hm],?_,?_⟩
  · rw [cap_large hv hc hiv]
    have h2 : (v.items.erase i).card = 2 := by rw [card_erase_of_mem hiv,h3]
    have hu := v.private_le_size hiv (by decide : 2 ≤ 2) h2.ge
    norm_num at hu
    apply le_min <;> linarith only [hu,v.lt_add hiv,mass_erase inst.val hiv]
  rcases le_total (dynCap A i) (1/2) with hl|hl
  · exact (min_le_left _ _).trans (by linarith only [hl])
  exact (min_le_right _ _).trans (by linarith only [hl])

end NoPay
end SantaClausGap
