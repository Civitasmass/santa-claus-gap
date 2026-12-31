module

public import SantaClausGap.Topology
public import Mathlib.Data.Finset.Max

/-! Section 2. Thin configurations, prices and legal moves. -/

@[expose] public section

noncomputable section
open Finset
namespace SantaClausGap

structure PriceParams where
  d : ℝ
  pos : 0 < d
  barrier : 0 ≤ 256 * d ^ 2 + 38 * d - 9
  upper : d ≤ 13 / 102

namespace PriceParams
variable (p : PriceParams)

def R := 3 + p.d
def s := 1 / p.d
def δ := 1 - 6 * p.d
def H := 7 - 13 / 2 * p.d
def L (_ : PriceParams) : ℝ := 31 / 5
def h := 3 / 10 * p.d

theorem lower : 637 / 5000 < p.d := by
  by_contra! h
  nlinarith [p.barrier, p.pos]

theorem sd : p.s * p.d = 1 := div_mul_cancel₀ _ p.pos.ne'
theorem s_bounds : 13 / 2 < p.s ∧ p.s < 5000 / 637 := by
  unfold s
  rw [lt_div_iff₀ p.pos, div_lt_iff₀ p.pos]
  constructor <;> linarith [p.upper, p.lower]

theorem s_lt : p.s < 8 := by linarith [p.s_bounds.2]
theorem δ_bounds : 0 < p.δ ∧ p.δ < 1 / 4 := by
  unfold δ
  constructor <;> linarith [p.lower, p.upper]
theorem H_bounds : 6 < p.H ∧ p.H < 25 / 4 := by
  unfold H
  constructor <;> linarith [p.lower, p.upper]
theorem h_pos : 0 < p.h := by unfold h; linarith [p.pos]
theorem coupled : (p.s - 6) * p.d = p.δ ∧ p.H - 6 + p.d / 2 = p.δ ∧
    6 * (p.R - 1) = 13 - p.δ ∧ p.H + 6 + 13 / 2 * p.d = 13 := by
  unfold δ H R
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [p.sd]

theorem peak : 4 * p.H + 6 + p.δ + (p.s - 6) / 8 + p.s ≤ 39 := by
  apply le_of_mul_le_mul_right _ p.pos
  unfold δ H
  linarith [p.sd, p.barrier]
end PriceParams

def rationalParams : PriceParams := ⟨13/102, by norm_num, by norm_num, le_rfl⟩

def radicalParams : PriceParams where
  d := (Real.sqrt 2665 - 19) / 256
  pos := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2665 by norm_num), Real.sqrt_nonneg 2665]
  barrier := by linarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2665 by norm_num)]
  upper := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2665 by norm_num)]

theorem rational_R : rationalParams.R = 319 / 102 := by norm_num [PriceParams.R, rationalParams]
theorem radical_R : radicalParams.R = 3 + (Real.sqrt 2665 - 19) / 256 := rfl

def gPrice (p : PriceParams) (u : ℝ) := min (p.s * u) (min (6 * u + p.δ) p.H)
def lPrice (p : PriceParams) (u : ℝ) := min (13 / 2 * u) (p.L * u + p.h)
def fPrice (_ : PriceParams) (u : ℝ) := 6 * u

variable (p : PriceParams)

theorem gPrice_mono : Monotone (gPrice p) := by
  intro x y h
  exact min_le_min (mul_le_mul_of_nonneg_left h (by linarith [p.s_bounds.1]))
    (min_le_min (by linarith) le_rfl)
theorem lPrice_mono : Monotone (lPrice p) := by
  intro x y h
  unfold lPrice PriceParams.L
  apply min_le_min <;> linarith
theorem fPrice_mono : Monotone (fPrice p) := by
  intro x y h
  unfold fPrice
  linarith

variable {u : ℝ}
theorem gPrice_lower (h : 0 ≤ u) (hu : u ≤ 1) : 6 * u ≤ gPrice p u :=
  le_min (mul_le_mul_of_nonneg_right (by linarith [p.s_bounds.1]) h)
    (le_min (by linarith [p.δ_bounds.1]) (by linarith [p.H_bounds.1]))
theorem lPrice_lower (h : 0 ≤ u) : 6 * u ≤ lPrice p u := by
  unfold lPrice PriceParams.L
  apply le_min <;> linarith [p.h_pos]
theorem fPrice_lower : 6 * u ≤ fPrice p u := le_rfl
theorem lPrice_half : lPrice p u ≤ 13 / 2 * u := min_le_left _ _
theorem fPrice_half (h : 0 ≤ u) : fPrice p u ≤ 13 / 2 * u := by unfold fPrice; linarith
theorem g_s (u : ℝ) : gPrice p u ≤ p.s * u := min_le_left _ _
theorem g_δ (u : ℝ) : gPrice p u ≤ 6 * u + p.δ :=
  (min_le_right _ _).trans (min_le_left _ _)
theorem g_H (u : ℝ) : gPrice p u ≤ p.H :=
  (min_le_right _ _).trans (min_le_right _ _)

variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
  {inst : Instance P I} {p : PriceParams} {a b i : I} {S T : Finset I}

section Sums
variable {J : Type*} [DecidableEq J] {f : J → ℝ} {A B : Finset J} {x y : J}

def mass (f : J → ℝ) (A : Finset J) := ∑ x ∈ A, f x
def NN (f : J → ℝ) := ∀ x, 0 ≤ f x

theorem mass_erase (f : J → ℝ) (hx : x ∈ A) : mass f (A.erase x) + f x = mass f A :=
  sum_erase_add _ _ hx

omit [DecidableEq J] in
@[simp] theorem mass_empty (f : J → ℝ) : mass f ∅ = 0 := sum_empty
omit [DecidableEq J] in
@[simp] theorem mass_single (f : J → ℝ) (x : J) : mass f {x} = f x := sum_singleton _ _
theorem mass_pair (f : J → ℝ) (h : x ≠ y) : mass f {x,y} = f x + f y := by
  simp [mass, h]
theorem mass_split (f : J → ℝ) (A B : Finset J) :
    mass f (A \ B) + mass f (A ∩ B) = mass f A := by
  simpa only [mass, sdiff_inter_self_left] using (sum_sdiff (inter_subset_left (s₁ := A) (s₂ := B)) (f := f))
theorem mass_diff (f : J → ℝ) (h : B ⊆ A) : mass f (A \ B) + mass f B = mass f A :=
  sum_sdiff h
omit [DecidableEq J] in
theorem NN.nonneg (hf : NN f) (A : Finset J) : 0 ≤ mass f A := sum_nonneg fun x _ => hf x
omit [DecidableEq J] in
theorem NN.mono (hf : NN f) (h : A ⊆ B) : mass f A ≤ mass f B :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => hf x
theorem NN.union (hf : NN f) (A B : Finset J) :
    mass f (A ∪ B) ≤ mass f A + mass f B :=
  (le_add_of_nonneg_right (hf.nonneg (A ∩ B))).trans_eq (sum_union_inter)
theorem NN.shared (hf : NN f) (ha : x ∈ A) (hb : x ∈ B) :
    mass f (A ∪ B) + f x ≤ mass f A + mass f B := by
  have h := hf.mono (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha,hb⟩))
  rw [mass_single] at h
  exact (add_le_add le_rfl h).trans_eq (sum_union_inter)
theorem NN.insert (hf : NN f) (x : J) (A : Finset J) : mass f (insert x A) ≤ f x + mass f A := by
  simpa using hf.union {x} A
omit [DecidableEq J] in
theorem mass_affine {g : J → ℝ} {r t : ℝ} (h : ∀ i ∈ A, f i ≤ r * g i + t) :
    mass f A ≤ r * mass g A + A.card * t := by
  simpa [mass, sum_add_distrib, ← mul_sum] using sum_le_sum h
omit [DecidableEq J] in
theorem mass_scale {g : J → ℝ} {r : ℝ} (h : ∀ i ∈ A, f i ≤ r * g i) :
    mass f A ≤ r * mass g A := by
  simpa [mass, ← mul_sum] using sum_le_sum h
omit [DecidableEq J] in
theorem mass_const {r : ℝ} (h : ∀ i ∈ A, f i ≤ r) : mass f A ≤ A.card * r := by
  simpa [mass] using sum_le_sum h

end Sums

abbrev g (p : PriceParams) (inst : Instance P I) (i : I) := gPrice p (inst.val i)
abbrev l (p : PriceParams) (inst : Instance P I) (i : I) := lPrice p (inst.val i)
abbrev f (p : PriceParams) (inst : Instance P I) (i : I) := fPrice p (inst.val i)

theorem valNN (inst : Instance P I) : NN inst.val := inst.val_nonneg
theorem gNN (p : PriceParams) (inst : Instance P I) : NN (g p inst) := by
  intro x
  exact le_min (mul_nonneg (by linarith [p.s_bounds.1]) (inst.val_nonneg x))
    (le_min (by linarith [p.δ_bounds.1, inst.val_nonneg x]) (by linarith [p.H_bounds.1]))
theorem gSlope (p : PriceParams) (inst : Instance P I) (A : Finset I) :
    mass (g p inst) A ≤ p.s * mass inst.val A := mass_scale fun _ _ => g_s p _
theorem gEight (p : PriceParams) (inst : Instance P I) (A : Finset I) :
    mass (g p inst) A ≤ 8 * mass inst.val A :=
  (gSlope p inst A).trans (mul_le_mul_of_nonneg_right p.s_lt.le ((valNN inst).nonneg A))
theorem gAffine (p : PriceParams) (inst : Instance P I) (A : Finset I) :
    mass (g p inst) A ≤ 6 * mass inst.val A + A.card * p.δ := mass_affine fun _ _ => g_δ p _
theorem gQuarter (p : PriceParams) (inst : Instance P I) (A : Finset I) :
    mass (g p inst) A ≤ 6 * mass inst.val A + A.card * (1 / 4) :=
  (gAffine p inst A).trans (by gcongr; exact p.δ_bounds.2.le)
theorem gCap (p : PriceParams) (inst : Instance P I) (A : Finset I) :
    mass (g p inst) A ≤ A.card * p.H := mass_const fun _ _ => g_H p _

/-- Sum the deletion inequalities and optionally round the size down to k. -/
theorem erase_average {J : Type*} [DecidableEq J] {A : Finset J} {w : J → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (he : ∀ x ∈ A, mass w (A.erase x) < t)
    {k : ℕ} (hk : 2 ≤ k) (ha : k ≤ A.card) :
    mass w A < k * t / ((k : ℝ) - 1) := by
  have h : (A.card : ℝ) * (mass w A - t) < mass w A := by
    have h' := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < A.card by omega))
      (f := fun _ => mass w A - t) (g := w) (fun x hx => by
        linarith only [he x hx, mass_erase w hx])
    simpa only [mass, sum_const, nsmul_eq_mul] using h'
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : (k : ℝ) ≤ A.card := by exact_mod_cast ha
  rw [lt_div_iff₀ (by linarith : (0 : ℝ) < k - 1)]
  rcases le_total t (mass w A) with h' | h'
  · nlinarith
  · nlinarith

namespace Bundle
variable (v : Bundle inst 1)

theorem one : 1 ≤ mass inst.val v.items := v.minimal.2.1
theorem small {A : Finset I} (ha : A ⊂ v.items) : mass inst.val A < 1 := v.minimal.2.2 _ ha
theorem drop (hi : i ∈ v.items) : mass inst.val (v.items.erase i) < 1 :=
  v.small (erase_ssubset hi)
theorem lt_add (hi : i ∈ v.items) : mass inst.val v.items < 1 + inst.val i := by
  linarith only [v.drop hi, mass_erase inst.val hi]
theorem nonempty : v.items.Nonempty := by
  by_contra! h
  have := v.one
  norm_num [h] at this
theorem item_lt (hc : 2 ≤ v.items.card) (hi : i ∈ v.items) : inst.val i < 1 := by
  rw [← mass_single inst.val i]
  exact v.small ⟨singleton_subset_iff.mpr hi, by
    intro h
    have := card_le_card h
    simp at this
    omega⟩

theorem eq_of_ge (h : S ⊆ v.items) (hv : 1 ≤ mass inst.val S) : v.items = S := by
  exact Subset.antisymm (by_contra fun hh => hv.not_gt (v.small ⟨h,hh⟩)) h

theorem value_le_size {k : ℕ} (hk : 2 ≤ k) (hc : k ≤ v.items.card) :
    mass inst.val v.items < k / ((k : ℝ) - 1) := by
  simpa only [mul_one] using erase_average (by norm_num : (0 : ℝ) ≤ 1)
    (fun _ hx => v.drop hx) hk hc

theorem bundle_val (hc : 2 ≤ v.items.card) :
    mass inst.val v.items < v.items.card / ((v.items.card : ℝ) - 1) :=
  v.value_le_size hc le_rfl

theorem private_le_size (hi : i ∈ v.items) {k : ℕ} (hk : 2 ≤ k)
    (hc : k ≤ (v.items.erase i).card) :
    mass inst.val (v.items.erase i) < k * (1 - inst.val i) / ((k : ℝ) - 1) := by
  have hi' : inst.val i < 1 := v.item_lt (by
    rw [card_erase_of_mem hi] at hc
    omega) hi
  apply erase_average (sub_nonneg.mpr hi'.le) _ hk hc
  intro y hy
  obtain ⟨hne, hy⟩ := mem_erase.mp hy
  rw [erase_right_comm]
  linarith only [v.drop hy, mass_erase inst.val (mem_erase.mpr ⟨hne.symm,hi⟩)]

theorem private_val (hi : i ∈ v.items) (hc : 2 ≤ (v.items.erase i).card) :
    let n : ℝ := (v.items.erase i).card
    mass inst.val (v.items.erase i) < min 1 (n * (1 - inst.val i) / (n - 1)) :=
  lt_min (v.drop hi) (v.private_le_size hi hc le_rfl)

theorem M_bound (p : PriceParams) (hc : 3 ≤ v.items.card) :
    mass (g p inst) v.items ≤ 39 / 4 := by
  by_cases hr : 6 ≤ v.items.card
  · have h := v.value_le_size (by decide : 2 ≤ 6) hr
    norm_num at h
    linarith only [h, gEight p inst v.items]
  have h := v.bundle_val (by omega)
  have e := gQuarter p inst v.items
  have hr' : v.items.card = 3 ∨ v.items.card = 4 ∨ v.items.card = 5 := by omega
  rcases hr' with hh|hh|hh <;> rw [hh] at h e <;> norm_num at h e <;> linarith

theorem g_bound (p : PriceParams) : mass (g p inst) v.items ≤ 2 * p.H := by
  by_cases h : 3 ≤ v.items.card
  · linarith only [v.M_bound p h, p.H_bounds.1]
  have hc : (v.items.card : ℝ) ≤ 2 := by exact_mod_cast (show v.items.card ≤ 2 by omega)
  exact (gCap p inst v.items).trans
    (mul_le_mul_of_nonneg_right hc (by linarith [p.H_bounds.1]))

end Bundle

/-- Edges are stored on the original labels. Only their restriction to V is active. -/
structure State (inst : Instance P I) where
  V : Finset (Bundle inst 1)
  G : SimpleGraph (Bundle inst 1)
  sub : G ≤ allocationGraph inst 1
  rank : ℕ
  finite : eta (G.induce (↑V : Set (Bundle inst 1))) = rank

namespace State
variable {A B C : State inst} {v w u : Bundle inst 1}

abbrev graph (A : State inst) := A.G.induce (↑A.V : Set (Bundle inst 1))

structure Adj (A : State inst) (v w : Bundle inst 1) : Prop where
  left : v ∈ A.V
  right : w ∈ A.V
  edge : A.G.Adj v w

theorem Adj.symm (h : A.Adj v w) : A.Adj w v := ⟨h.right, h.left, h.edge.symm⟩
theorem Adj.labels (h : A.Adj v w) : v.player ≠ w.player := (A.sub h.edge).1
theorem Adj.meet (h : A.Adj v w) : ∃ i ∈ v.items, i ∈ w.items :=
  not_disjoint_iff.mp (A.sub h.edge).2

theorem incident (hv : v ∈ A.V) : ∃ w, A.Adj v w := by
  by_contra! hn
  have h := eta_isolated_eq_top A.graph ⟨v,hv⟩ (fun w hw => hn w ⟨hv,w.property,hw⟩)
  exact WithTop.coe_ne_top (A.finite.symm.trans h)

/-- In the deletion alternative of the dichotomy, eta may stay equal or decrease. -/
structure Del (A B : State inst) (v w : Bundle inst 1) : Prop where
  adj : A.Adj v w
  verts : B.V = A.V
  edges : B.G = deleteEdge A.G v w
  le : B.rank ≤ A.rank

structure Blast (A B : State inst) (v w : Bundle inst 1) : Prop where
  adj : A.Adj v w
  verts : ∀ u, u ∈ B.V ↔ u ∈ A.V ∧ u ≠ v ∧ u ≠ w ∧ ¬A.G.Adj v u ∧ ¬A.G.Adj w u
  edges : B.G = A.G
  le : B.rank + 1 ≤ A.rank

theorem dichotomy (h : A.Adj v w) : (∃ B, Del A B v w) ∨ (∃ B, Blast A B v w) := by
  classical
  let x : (↑A.V : Set (Bundle inst 1)) := ⟨v,h.left⟩
  let y : (↑A.V : Set (Bundle inst 1)) := ⟨w,h.right⟩
  have hf : eta A.graph < ⊤ := A.finite.trans_lt (WithTop.coe_lt_top _)
  rcases eta_del_or_explode A.graph hf (show A.graph.Adj x y from h.edge) with hd | hb
  · left
    have he : (deleteEdge A.G v w).induce (↑A.V : Set (Bundle inst 1)) =
        deleteEdge A.graph x y := by
      ext a b
      change (deleteEdge A.G v w).Adj a.val b.val ↔ _
      rw [deleteEdge_adj, deleteEdge_adj]
      simp only [Subtype.ext_iff, x, y]
      rfl
    change eta (deleteEdge A.graph x y) ≤ _ at hd
    rw [← he] at hd
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (hd.trans_lt hf).ne
    exact ⟨⟨A.V, deleteEdge A.G v w, (SimpleGraph.deleteEdges_le _).trans A.sub, n, hn.symm⟩,
      h, rfl, rfl, WithTop.coe_le_coe.mp (hn.trans_le (hd.trans_eq A.finite))⟩
  · right
    let T := A.V.filter (fun u => u ∈ survivors A.G v w)
    have ht (u) : u ∈ T ↔ u ∈ A.V ∧ u ≠ v ∧ u ≠ w ∧ ¬A.G.Adj v u ∧ ¬A.G.Adj w u :=
      mem_filter
    let e : survivors A.graph x y ≃ (↑T : Set (Bundle inst 1)) :=
      { toFun := fun u => ⟨u.val.val, (ht _).mpr ⟨u.val.property,
          fun he => u.property.1 (Subtype.ext he), fun he => u.property.2.1 (Subtype.ext he),
          u.property.2.2⟩⟩
        invFun := fun u => ⟨⟨u.val, ((ht _).mp u.property).1⟩, by
          obtain ⟨_, h1,h2,h3⟩ := (ht _).mp u.property
          exact ⟨fun he => h1 (congrArg Subtype.val he), fun he => h2 (congrArg Subtype.val he),h3⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have he := Simplicial.eta_relabel (explode A.graph x y)
      (A.G.induce (↑T : Set (Bundle inst 1))) e (fun _ _ => Iff.rfl)
    have hle := (add_le_add he (le_refl (1 : WithTop ℕ))).trans hb
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp
      ((le_add_of_nonneg_right (show (0 : WithTop ℕ) ≤ 1 by exact bot_le)).trans
        hle |>.trans_lt hf).ne
    refine ⟨⟨T, A.G, A.sub, n, hn.symm⟩, h, ht, rfl, ?_⟩
    change n + 1 ≤ A.rank
    apply WithTop.coe_le_coe.mp
    rw [WithTop.coe_add, hn]
    exact hle.trans_eq A.finite

/-- B is obtained by restricting the vertices and edges of A. -/
structure Sub (A B : State inst) : Prop where
  verts : B.V ⊆ A.V
  edges : B.G ≤ A.G

theorem Sub.refl (A : State inst) : Sub A A := ⟨Subset.rfl,le_rfl⟩
theorem Sub.trans (h : Sub A B) (k : Sub B C) : Sub A C :=
  ⟨k.verts.trans h.verts, k.edges.trans h.edges⟩
theorem Sub.adj (h : Sub A B) (e : B.Adj v w) : A.Adj v w :=
  ⟨h.verts e.left,h.verts e.right,h.edges e.edge⟩

theorem Del.sub (h : Del A B v w) : Sub A B :=
  ⟨h.verts.le, h.edges.le.trans (SimpleGraph.deleteEdges_le _)⟩
theorem Blast.sub (h : Blast A B v w) : Sub A B :=
  ⟨fun _ hu => ((h.verts _).mp hu).1, h.edges.le⟩

/-- The index counts explosions only. -/
inductive Run : State inst → State inst → ℕ → Prop
  | refl (A : State inst) : Run A A 0
  | del {A B : State inst} {v w : Bundle inst 1} : Del A B v w → Run A B 0
  | blast {A B : State inst} {v w : Bundle inst 1} : Blast A B v w → Run A B 1
  | trans {A B C : State inst} {m n : ℕ} : Run A B m → Run B C n → Run A C (m+n)

variable {m n : ℕ}

theorem Run.sub (h : Run A B n) : Sub A B := by
  induction h with
  | refl => exact .refl _
  | del e => exact e.sub
  | blast e => exact e.sub
  | trans _ _ ih ik => exact ih.trans ik

theorem Run.le (h : Run A B n) : B.rank + n ≤ A.rank := by
  induction h with
  | refl => exact le_rfl
  | del e => exact e.le
  | blast e => exact e.le
  | trans _ _ ih ik => omega

theorem Run.zero (h : Run A B 0) : B.V = A.V := by
  generalize he : 0 = n at h
  induction h with
  | refl => rfl
  | del e => exact e.verts
  | blast => contradiction
  | trans _ _ ih ik => exact (ik (by omega)).trans (ih (by omega))

open scoped Classical in
def size (A : State inst) := A.rank + (univ.filter fun t : Bundle inst 1 × Bundle inst 1 =>
  A.G.Adj t.1 t.2).card

theorem Run.size_le (h : Run A B n) : B.size + n ≤ A.size := by
  classical
  have he := card_le_card (show (univ.filter fun t : Bundle inst 1 × Bundle inst 1 =>
    B.G.Adj t.1 t.2) ⊆ (univ.filter fun t => A.G.Adj t.1 t.2) from
      fun _ ht => mem_filter.mpr ⟨mem_univ _,h.sub.edges (mem_filter.mp ht).2⟩)
  unfold size
  have := h.le
  omega

theorem Del.lt (h : Del A B v w) : B.size < A.size := by
  classical
  have he : (univ.filter fun t : Bundle inst 1 × Bundle inst 1 => B.G.Adj t.1 t.2) ⊂
      (univ.filter fun t => A.G.Adj t.1 t.2) := by
    refine ⟨fun _ ht => mem_filter.mpr ⟨mem_univ _,h.sub.edges (mem_filter.mp ht).2⟩, fun he => ?_⟩
    have hb : B.G.Adj v w := (mem_filter.mp (he (mem_filter.mpr
      ⟨mem_univ (v,w),h.adj.edge⟩))).2
    rw [h.edges, deleteEdge_adj] at hb
    exact hb.2 (.inl ⟨rfl,rfl⟩)
  exact Nat.add_lt_add_of_le_of_lt h.le (card_lt_card he)

theorem prune (A : State inst) (test : Bundle inst 1 → Bundle inst 1 → Prop) :
    ∃ B, Run A B 0 ∧ ∀ v w, B.Adj v w → test v w → ∃ C, Blast B C v w := by
  by_cases h : ∃ v w B, Del A B v w ∧ test v w
  · obtain ⟨v,w,B,e,_⟩ := h
    obtain ⟨C,hc,hb⟩ := prune B test
    exact ⟨C,(Run.del e).trans hc,hb⟩
  exact ⟨A,.refl A,fun v w he ht => (dichotomy he).resolve_left
    (fun ⟨B,e⟩ => h ⟨v,w,B,e,ht⟩)⟩
termination_by A.size
decreasing_by exact e.lt

def Hits (S : Finset I) (v : Bundle inst 1) : Prop := ∃ i ∈ v.items, i ∈ S

structure Batch (A B : State inst) (n : ℕ) (S : Finset I) : Prop where
  run : Run A B n
  hit : ∀ v ∈ A.V, v ∉ B.V → Hits S v

theorem Batch.mono (h : Batch A B n S) (ht : S ⊆ T) : Batch A B n T := by
  refine ⟨h.run, fun v hv hn => ?_⟩
  obtain ⟨i,hi,hs⟩ := h.hit v hv hn
  exact ⟨i,hi,ht hs⟩
theorem Batch.trans (h : Batch A B m S) (k : Batch B C n T) : Batch A C (m+n) (S ∪ T) := by
  refine ⟨h.run.trans k.run, fun v hv hn => ?_⟩
  by_cases hb : v ∈ B.V
  · exact (k.mono subset_union_right).hit v hb hn
  exact (h.mono subset_union_left).hit v hv hb

theorem Blast.cover (e : Blast A B v w) (hs : w.items ⊆ S)
    (h : ∀ u, A.Adj v u → Hits S u) : Batch A B 1 S := by
  refine ⟨.blast e, fun u hu hn => ?_⟩
  by_cases hv : u = v
  · subst u
    obtain ⟨i,hi,hw⟩ := e.adj.meet
    exact ⟨i,hi,hs hw⟩
  by_cases hw : u = w
  · subst u
    obtain ⟨i,hi⟩ := w.nonempty
    exact ⟨i,hi,hs hi⟩
  by_cases ha : A.G.Adj v u
  · exact h u ⟨e.adj.left,hu,ha⟩
  have hb : A.Adj u w := ⟨hu,e.adj.right,SimpleGraph.Adj.symm
    (by_contra fun h' => hn ((e.verts _).mpr ⟨hu,hv,hw,ha,h'⟩))⟩
  obtain ⟨i,hi,hw⟩ := hb.meet
  exact ⟨i,hi,hs hw⟩

theorem Blast.batch (e : Blast A B v w) : Batch A B 1 (v.items ∪ w.items) := by
  apply e.cover subset_union_right
  intro u hu
  obtain ⟨i,hi,hv⟩ := hu.symm.meet
  exact ⟨i,hi,mem_union_left _ hv⟩

/-- A single explosion, possibly preceded by edge deletions. -/
def Shot (A B : State inst) (v w : Bundle inst 1) :=
  ∃ C, Run A C 0 ∧ Blast C B v w

theorem Blast.shot (e : Blast A B v w) : Shot A B v w := ⟨A,.refl _,e⟩
theorem Shot.adj (e : Shot A B v w) : A.Adj v w := by
  obtain ⟨_,h,k⟩ := e
  exact h.sub.adj k.adj
theorem Shot.batch (e : Shot A B v w) : Batch A B 1 (v.items ∪ w.items) := by
  obtain ⟨C,h,k⟩ := e
  exact ⟨h.trans (.blast k),by rw [← h.zero]; exact k.batch.hit⟩
theorem Shot.survive (e : Shot A B v w) (hu : u ∈ A.V) (hv : u ≠ v) (hw : u ≠ w)
    (ha : ¬ A.Adj v u) (hb : ¬ A.Adj w u) : u ∈ B.V := by
  have he := e.adj
  obtain ⟨C,h,k⟩ := e
  exact (k.verts u).mpr ⟨h.zero.symm ▸ hu,hv,hw,
    fun h' => ha ⟨he.left,hu,h.sub.edges h'⟩,fun h' => hb ⟨he.right,hu,h.sub.edges h'⟩⟩
theorem Shot.same (e : Shot A B v w) (hu : u ∈ A.V) (hv : u ≠ v)
    (hp : u.player = v.player) (hb : ¬ A.Adj w u) : u ∈ B.V :=
  e.survive hu hv (fun he => e.adj.labels (hp.symm.trans (congrArg Bundle.player he)))
    (fun h => h.labels hp.symm) hb
theorem Shot.keep (e : Shot A B v w) (hu : u ∈ A.V) (hp : u.player = v.player)
    (hd : ∀ i ∈ u.items, i ∉ w.items) : u ∈ B.V := by
  apply e.same hu _ hp
  · intro h
    obtain ⟨i,hi,hw⟩ := h.symm.meet
    exact hd i hi hw
  · rintro rfl
    obtain ⟨i,hi,hw⟩ := e.adj.meet
    exact hd i hi hw

theorem force (hv : v ∈ A.V) : ∃ B w, Shot A B v w := by
  obtain ⟨C,h,k⟩ := A.prune (fun u _ => u = v)
  obtain ⟨w,hw⟩ := incident (show v ∈ C.V from h.zero.symm ▸ hv)
  obtain ⟨B,hb⟩ := k v w hw rfl
  exact ⟨B,w,C,h,hb⟩

end State
open State

def Thin (inst : Instance P I) (S : Finset I) : Prop := ∀ i ∈ S, inst.val i < 1

theorem Thin.sub (h : Thin inst T) (hs : S ⊆ T) : Thin inst S := fun i hi => h i (hs hi)
theorem Thin.card {v : Bundle inst 1} (h : Thin inst v.items) : 2 ≤ v.items.card := by
  obtain ⟨i,hi⟩ := v.nonempty
  by_contra! hc
  have he := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
    (by rw [card_singleton]; omega)
  have := v.one
  rw [← he,mass_single] at this
  exact (h i hi).not_ge this

def fats (inst : Instance P I) (Q : Finset P) : Finset I :=
  (Q.biUnion inst.desires).filter (fun i => 1 ≤ inst.val i)

def initial (inst : Instance P I) (Q : Finset P) := onParts (allocationGraph inst 1) Bundle.player Q

variable {Q : Finset P} {A B C : State inst} {v w u : Bundle inst 1} {n m : ℕ}

theorem startState (hf : eta (initial inst Q) < ⊤) : ∃ A : State inst,
    (∀ v, v ∈ A.V ↔ v.player ∈ Q) ∧ A.G = allocationGraph inst 1 ∧
    eta (initial inst Q) = A.rank := by
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp hf.ne
  let V := univ.filter fun v : Bundle inst 1 => v.player ∈ Q
  let e : (↑V : Set (Bundle inst 1)) ≃ {v : Bundle inst 1 | v.player ∈ Q} :=
    ⟨fun v => ⟨v.val,(mem_filter.mp v.property).2⟩,
     fun v => ⟨v.val,mem_filter.mpr ⟨mem_univ _,v.property⟩⟩,fun _ => rfl,fun _ => rfl⟩
  have he' := Simplicial.eta_relabel (initial inst Q)
    ((allocationGraph inst 1).induce (↑V : Set (Bundle inst 1))) e.symm
      (fun _ _ => Iff.rfl)
  have hk := Simplicial.eta_relabel ((allocationGraph inst 1).induce (↑V : Set (Bundle inst 1)))
    (initial inst Q) e (fun _ _ => Iff.rfl)
  exact ⟨⟨V,_,le_rfl,n,(le_antisymm he' hk).trans hn.symm⟩,by simp [V],rfl,hn.symm⟩

theorem fat_single (hi : i ∈ v.items) (hf : 1 ≤ inst.val i) : v.items = {i} :=
  v.eq_of_ge (singleton_subset_iff.mpr hi) (by rwa [mass_single])

theorem fat_clique (h : A.G = allocationGraph inst 1) (hv : v ∈ A.V)
    (hw : w ∈ A.V) (hi : i ∈ v.items) (hf : 1 ≤ inst.val i) :
    A.Adj v w ↔ v.player ≠ w.player ∧ w.items = {i} := by
  have he := fat_single hi hf
  constructor
  · intro e
    obtain ⟨j,hj,hj'⟩ := e.meet
    rw [he,mem_singleton] at hj
    exact ⟨e.labels,fat_single (hj ▸ hj') hf⟩
  rintro ⟨hn,hh⟩
  refine ⟨hv,hw,?_⟩
  rw [h,allocationGraph_adj]
  exact ⟨hn,not_disjoint_iff.mpr ⟨i,hi,by simp [hh]⟩⟩

theorem single_bundle {q : P} (hi : i ∈ inst.desires q) (hf : 1 ≤ inst.val i) :
    MinimalBundle inst 1 q {i} := by
  refine ⟨singleton_subset_iff.mpr hi, by simpa, fun S hs => ?_⟩
  have h := card_lt_card hs
  rw [card_singleton] at h
  rw [card_eq_zero.mp (by omega : S.card = 0)]
  norm_num

/-- Each forced fat explosion is covered by a single fat item. -/
theorem clearFat (A : State inst) : ∃ B n S, Batch A B n S ∧ S.card ≤ n ∧
    (∀ i ∈ S, 1 ≤ inst.val i) ∧ ∀ v ∈ B.V, Thin inst v.items := by
  by_cases h : ∀ v ∈ A.V, Thin inst v.items
  · exact ⟨A,0,∅,⟨.refl _,fun _ hv hn => (hn hv).elim⟩,le_rfl,by simp,h⟩
  unfold Thin at h
  push Not at h
  obtain ⟨v,hv,i,hi,hf⟩ := h
  obtain ⟨B,w,e⟩ := force hv
  have he := e.batch
  obtain ⟨j,hj,hj'⟩ := e.adj.meet
  rw [fat_single hi hf,mem_singleton] at hj
  subst j
  rw [fat_single hi hf,fat_single hj' hf,union_idempotent] at he
  have hlt : B.rank < A.rank := he.run.le
  obtain ⟨C,n,S,hc,hs,hs',ht⟩ := clearFat B
  refine ⟨C,1+n,_,he.trans hc,?_,?_,ht⟩
  · exact (card_union_le _ _).trans (Nat.add_le_add_left hs 1)
  · simpa using And.intro hf hs'
termination_by A.rank

/-- Among the original thin bundles of Q, only bundles hit by W may be absent. -/
structure Ready (Q : Finset P) (A : State inst) (W : Finset I) : Prop where
  thin : ∀ v ∈ A.V, Thin inst v.items
  label : ∀ v ∈ A.V, v.player ∈ Q
  paid : Thin inst W
  present : ∀ v : Bundle inst 1, v.player ∈ Q → Thin inst v.items →
    Disjoint v.items W → v ∈ A.V

theorem fat_reduction (hf : eta (initial inst Q) < ⊤) :
    ∃ A B n, (∀ v, v ∈ A.V ↔ v.player ∈ Q) ∧ A.G = allocationGraph inst 1 ∧
      eta (initial inst Q) = A.rank ∧ Run A B n ∧ (fats inst Q).card ≤ n ∧ Ready Q B ∅ := by
  obtain ⟨A,ha,hg,he⟩ := startState hf
  obtain ⟨B,n,S,hb,hs,hs',ht⟩ := clearFat A
  refine ⟨A,B,n,ha,hg,he,hb.run,?_,ht,fun v hv => (ha v).mp (hb.run.sub.verts hv),
    by simp [Thin],?_⟩
  · refine (card_le_card ?_).trans hs
    intro i hi
    obtain ⟨hi,hf⟩ := mem_filter.mp hi
    obtain ⟨q,hq,hi⟩ := mem_biUnion.mp hi
    let v : Bundle inst 1 := ⟨(q,{i}),single_bundle hi hf⟩
    have hv : i ∈ v.items := mem_singleton_self _
    obtain ⟨j,hj,hj'⟩ := hb.hit v ((ha v).mpr hq) (fun h => hf.not_gt (ht v h i hv))
    exact (mem_singleton.mp (show j ∈ ({i} : Finset I) from hj)) ▸ hj'
  · intro v hv h _
    by_contra hn
    obtain ⟨i,hi,hi'⟩ := hb.hit v ((ha _).mpr hv) hn
    exact (h i hi).not_ge (hs' _ hi')

/-- The weights are indexed by the original player and configuration. -/
structure ThinCLP (inst : Instance P I) (Q : Finset P) (R : ℝ) where
  x : P → Finset I → ℝ
  nonneg : ∀ q C, 0 ≤ x q C
  support : ∀ q ∈ Q, ∀ C, x q C ≠ 0 →
    C ⊆ inst.desires q ∧ Thin inst C ∧ R ≤ mass inst.val C
  total : ∑ q ∈ Q, ∑ C, x q C = ((Q.card - (fats inst Q).card : ℕ) : ℝ)
  load : ∀ i, (∑ q ∈ Q, ∑ C : Finset I with i ∈ C, x q C) ≤ 1

/-- The player lower bounds suffice without first normalizing each player.
    Scale the surviving mass down once, after charging fat configurations to F. -/
theorem thin_reduction {R : ℝ} (hc : CLPFeasible inst R) (hd : (fats inst Q).card < Q.card) :
    Nonempty (ThinCLP inst Q R) := by
  classical
  obtain ⟨x,hx,hs,ht,hl⟩ := hc
  let F := fats inst Q
  let y := fun q C => if Thin inst C then x q C else 0
  have hy (q C) : 0 ≤ y q C := by unfold y; split <;> simp [hx]
  have hy' (q C) : y q C ≤ x q C := by unfold y; split <;> simp [hx]
  have load (i : I) : (∑ q ∈ Q, ∑ C : Finset I with i ∈ C, x q C) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ Q)
      (fun q _ _ => sum_nonneg fun C _ => hx q C)).trans (hl i)
  let z := fun q (C : Finset I) i => if i ∈ C then x q C else 0
  have point (q) (hq : q ∈ Q) (C) : x q C ≤ y q C + ∑ i ∈ F, z q C i := by
    have hz (i) (_ : i ∈ F) : 0 ≤ z q C i := by unfold z; split <;> simp [hx]
    by_cases h : Thin inst C
    · simpa [y,h] using sum_nonneg hz
    by_cases h0 : x q C = 0
    · exact h0.trans_le (add_nonneg (hy q C) (sum_nonneg hz))
    unfold Thin at h
    push Not at h
    obtain ⟨i,hi,hf⟩ := h
    have hi' : i ∈ F := mem_filter.mpr ⟨mem_biUnion.mpr ⟨q,hq,(hs q C h0).1 hi⟩,hf⟩
    have he := single_le_sum hz hi'
    rw [show z q C i = x q C by simp [z,hi]] at he
    exact he.trans (le_add_of_nonneg_left (hy q C))
  let M := ∑ q ∈ Q, ∑ C, y q C
  have ht' : (Q.card : ℝ) ≤ M + F.card := by
    calc
      (Q.card : ℝ) = ∑ _q ∈ Q, (1 : ℝ) := by simp
      _ ≤ ∑ q ∈ Q, ∑ C, (y q C + ∑ i ∈ F, z q C i) :=
        sum_le_sum fun q hq => (ht q).trans (sum_le_sum fun C _ => point q hq C)
      _ = M + ∑ i ∈ F, ∑ q ∈ Q, ∑ C : Finset I with i ∈ C, x q C := by
        simp only [sum_add_distrib, M]
        congr 1
        rw [sum_comm (s := F)]
        exact sum_congr rfl fun q _ => by rw [sum_comm]; simp [z,sum_filter]
      _ ≤ M + F.card := by
        have h := sum_le_sum (s := F) (fun i _ => load i)
        simp only [sum_const,nsmul_eq_mul,mul_one] at h
        exact add_le_add le_rfl h
  let D : ℝ := ((Q.card - F.card : ℕ) : ℝ)
  have dp : 0 < D := by unfold D F; exact_mod_cast Nat.sub_pos_of_lt hd
  have dm : D ≤ M := by
    unfold D
    rw [Nat.cast_sub hd.le]
    linarith
  have mp := dp.trans_le dm
  have he : D / M ≤ 1 := by rw [div_le_iff₀ mp]; simpa
  refine ⟨⟨fun q C => D / M * y q C, fun q C => mul_nonneg (div_pos dp mp).le (hy q C),
    ?_,?_,?_⟩⟩
  · intro q _ C h
    have h' := right_ne_zero_of_mul h
    unfold y at h'
    split at h'
    · exact ⟨(hs q C h').1,by assumption,(hs q C h').2⟩
    · contradiction
  · simp only [← mul_sum]
    exact div_mul_cancel₀ D mp.ne'
  · intro i
    apply le_trans _ (load i)
    exact sum_le_sum fun q _ => sum_le_sum fun C _ =>
      (mul_le_of_le_one_left (hy q C) he).trans (hy' q C)

variable {φ : I → ℝ} {W U : Finset I}

structure Affordable (φ : I → ℝ) (A B : State inst) (W U : Finset I) (n : ℕ) : Prop where
  pos : 0 < n
  batch : Batch A B n (W ∪ U)
  fresh : Disjoint W U
  thin : Thin inst U
  cost : mass φ U ≤ 13 * n

structure StoppedState (inst : Instance P I) (Q : Finset P) (φ : I → ℝ) where
  A : State inst
  W : Finset I
  ready : Ready Q A W
  exhausted : ∀ B v w, ¬Del A B v w
  stop : ∀ B U n, ¬Affordable φ A B W U n

theorem Ready.next (h : Ready Q A W) (k : Batch A B n (W ∪ U)) (hu : Thin inst U) :
    Ready Q B (W ∪ U) := by
  refine ⟨fun v hv => h.thin v (k.run.sub.verts hv),
    fun v hv => h.label v (k.run.sub.verts hv),?_,?_⟩
  · intro i hi
    exact (mem_union.mp hi).elim (h.paid i) (hu i)
  · intro v hv ht hd
    by_contra hn
    obtain ⟨i,hi,hi'⟩ := k.hit v (h.present _ hv ht (disjoint_of_subset_right subset_union_left hd)) hn
    exact disjoint_left.mp hd hi hi'

theorem phase {A : State inst} {W : Finset I} (φ : I → ℝ) (h : Ready Q A W) :
    ∃ (Z : StoppedState inst Q φ) (n : ℕ), Run A Z.A n ∧ W ⊆ Z.W ∧
      mass φ (Z.W \ W) ≤ 13 * n := by
  by_cases he : ∃ B v w, Del A B v w
  · obtain ⟨B,v,w,e⟩ := he
    have hb : Ready Q B W := by
      exact ⟨fun u hu => h.thin _ (e.verts ▸ hu),fun u hu => h.label _ (e.verts ▸ hu),
        h.paid,fun u h1 h2 h3 => e.verts.symm ▸ h.present u h1 h2 h3⟩
    obtain ⟨Z,n,hr,hw,hc⟩ := phase φ hb
    exact ⟨Z,n,by simpa using (Run.del e).trans hr,hw,hc⟩
  by_cases ha : ∃ B U n, Affordable φ A B W U n
  · obtain ⟨B,U,n,k⟩ := ha
    obtain ⟨Z,m,hr,hw,hc⟩ := phase φ (h.next k.batch k.thin)
    have hs : W ⊆ Z.W := subset_union_left.trans hw
    refine ⟨Z,n+m,k.batch.run.trans hr,hs,?_⟩
    have hu : mass φ (W ∪ U) = mass φ W + mass φ U := sum_union k.fresh
    rw [Nat.cast_add]
    linarith only [mass_diff φ hs, mass_diff φ hw,hu,k.cost,hc]
  exact ⟨⟨A,W,h,fun B v w e => he ⟨B,v,w,e⟩,fun B U n k => ha ⟨B,U,n,k⟩⟩,0,
    .refl _,Subset.rfl,by simp⟩
termination_by A.size
decreasing_by
  · exact e.lt
  · have := k.batch.run.size_le
    have := k.pos
    omega

structure Phases (p : PriceParams) (Q : Finset P) (A : State inst) where
  first : StoppedState inst Q (g p inst)
  middle : StoppedState inst Q (l p inst)
  last : StoppedState inst Q (f p inst)
  n₀ : ℕ
  n₁ : ℕ
  n₂ : ℕ
  run₀ : Run A first.A n₀
  run₁ : Run first.A middle.A n₁
  run₂ : Run middle.A last.A n₂
  first_middle : first.W ⊆ middle.W
  middle_last : middle.W ⊆ last.W
  paid₀ : mass (g p inst) first.W ≤ 13 * n₀
  paid₁ : mass (l p inst) (middle.W \ first.W) ≤ 13 * n₁
  paid₂ : mass (f p inst) (last.W \ middle.W) ≤ 13 * n₂

namespace Phases
variable (d : Phases p Q A)

def N := d.n₀ + d.n₁ + d.n₂

theorem run : Run A d.last.A d.N := (d.run₀.trans d.run₁).trans d.run₂

/-- Each item is charged just at its first appearance in the cumulative cover. -/
def price_paid (i : I) : ℝ :=
  if i ∈ d.first.W then g p inst i else if i ∈ d.middle.W then l p inst i
  else if i ∈ d.last.W then f p inst i else 0

theorem paid : mass d.price_paid d.last.W ≤ 13 * d.N := by
  have h0 : mass d.price_paid d.first.W = mass (g p inst) d.first.W :=
    sum_congr rfl fun i hi => by simp [price_paid,hi]
  have h1 : mass d.price_paid (d.middle.W \ d.first.W) =
      mass (l p inst) (d.middle.W \ d.first.W) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    simp [price_paid,hi,hn]
  have h2 : mass d.price_paid (d.last.W \ d.middle.W) =
      mass (f p inst) (d.last.W \ d.middle.W) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    have hf : i ∉ d.first.W := fun h => hn (d.first_middle h)
    simp [price_paid,hi,hn,hf]
  unfold N
  push_cast
  linarith only [h0,h1,h2,mass_diff d.price_paid d.first_middle,
    mass_diff d.price_paid d.middle_last,d.paid₀,d.paid₁,d.paid₂]
end Phases

theorem three_phases (p : PriceParams) (h : Ready Q A ∅) : Nonempty (Phases p Q A) := by
  obtain ⟨X,n,hx,_,cx⟩ := phase (g p inst) h
  obtain ⟨Y,m,hy,hxy,cy⟩ := phase (l p inst) X.ready
  obtain ⟨Z,k,hz,hyz,cz⟩ := phase (f p inst) Y.ready
  simp only [sdiff_empty] at cx
  exact ⟨⟨X,Y,Z,n,m,k,hx,hy,hz,hxy,hyz,cx,cy,cz⟩⟩

/-- The reduction for one set of players, before terminal packing. -/
theorem stage2_reduction (p : PriceParams) (Q : Finset P) (hc : CLPFeasible inst p.R) :
    (Q.card : WithTop ℕ) ≤ eta (initial inst Q) ∨
    ((fats inst Q).card < Q.card ∧ Nonempty (ThinCLP inst Q p.R) ∧
      ∃ (A : State inst) (d : Phases p Q A), Ready Q A ∅ ∧
        ((d.last.A.rank + d.N + (fats inst Q).card : ℕ) : WithTop ℕ) ≤ eta (initial inst Q)) := by
  by_cases h : (Q.card : WithTop ℕ) ≤ eta (initial inst Q)
  · exact .inl h
  have hf := (lt_of_not_ge h).trans (WithTop.coe_lt_top _)
  obtain ⟨A,B,n,_,_,he,k,hn,hb⟩ := fat_reduction hf
  rw [he] at h ⊢
  have hq : A.rank < Q.card := WithTop.coe_lt_coe.mp (lt_of_not_ge h)
  have hd : (fats inst Q).card < Q.card := by have := k.le; omega
  obtain ⟨d⟩ := three_phases p hb
  refine .inr ⟨hd,thin_reduction hc hd,B,d,hb,WithTop.coe_le_coe.mpr ?_⟩
  exact (Nat.add_le_add d.run.le hn).trans k.le

structure Rates (inst : Instance P I) (φ : I → ℝ) : Prop where
  nn : NN φ
  item : ∀ i, inst.val i < 1 → φ i ≤ 13 / 2
  bundle : ∀ v : Bundle inst 1, Thin inst v.items → mass φ v.items ≤ 13

structure Half (inst : Instance P I) (φ : I → ℝ) : Prop where
  nn : NN φ
  ceil : ∀ i, φ i ≤ 13 / 2 * inst.val i

theorem Half.bound (h : Half inst φ) (S : Finset I) :
    mass φ S ≤ 13 / 2 * mass inst.val S := mass_scale fun i _ => h.ceil i

theorem Half.bundle_lt (h : Half inst φ) (hv : Thin inst v.items) : mass φ v.items < 13 := by
  have ht := v.value_le_size (by decide : 2 ≤ 2) hv.card
  norm_num at ht
  linarith [h.bound v.items]

theorem Half.rates (h : Half inst φ) : Rates inst φ :=
  ⟨h.nn,fun i hi => by linarith [h.ceil i],fun _ hv => (h.bundle_lt hv).le⟩

theorem gRates (p : PriceParams) (inst : Instance P I) : Rates inst (g p inst) :=
  ⟨gNN p inst,fun i _ => (g_H p _).trans (by linarith [p.H_bounds.2]),
    fun v _ => (v.g_bound p).trans (by linarith [p.H_bounds.2])⟩
theorem lHalf (p : PriceParams) (inst : Instance P I) : Half inst (l p inst) :=
  ⟨fun i => (mul_nonneg (by norm_num) (inst.val_nonneg i)).trans
    (lPrice_lower p (inst.val_nonneg i)),fun _ => lPrice_half p⟩
theorem fHalf (p : PriceParams) (inst : Instance P I) : Half inst (f p inst) :=
  ⟨fun i => mul_nonneg (by norm_num) (inst.val_nonneg i),fun i => fPrice_half p (inst.val_nonneg i)⟩

namespace StoppedState
variable (Z : StoppedState inst Q φ)

theorem blast (e : Z.A.Adj v w) : ∃ B, Blast Z.A B v w :=
  (dichotomy e).resolve_left fun ⟨B,h⟩ => Z.exhausted B v w h

theorem expensive (hf : NN φ) (k : Batch Z.A B n S) (hn : 0 < n) :
    13 * (n : ℝ) < mass φ (S \ Z.W) := by
  classical
  let U := (S \ Z.W).filter (fun i => inst.val i < 1)
  by_contra! h
  apply Z.stop B U n
  refine ⟨hn,⟨k.run,?_⟩,?_,fun i hi => (mem_filter.mp hi).2,
    (hf.mono (filter_subset _ _)).trans h⟩
  · intro v hv hn
    obtain ⟨i,hi,hs⟩ := k.hit v hv hn
    refine ⟨i,hi,mem_union.mpr (or_iff_not_imp_left.mpr fun hw => ?_)⟩
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs,hw⟩,Z.ready.thin v hv i hi⟩
  · exact disjoint_left.mpr fun _ hw hu => (mem_sdiff.mp (mem_filter.mp hu).1).2 hw

theorem over (hf : NN φ) (k : Batch Z.A B n S) (hn : 0 < n) :
    13 * (n : ℝ) < mass φ S := (Z.expensive hf k hn).trans_le (hf.mono sdiff_subset)

theorem one (hf : NN φ) (k : Batch Z.A B 1 S) : 13 < mass φ S := by
  simpa using Z.over hf k (by decide)
theorem two (hf : NN φ) (k : Batch Z.A B 2 S) : 26 < mass φ S := by
  have := Z.over hf k (by decide)
  norm_num at this
  exact this
theorem three (hf : NN φ) (k : Batch Z.A B 3 S) : 39 < mass φ S := by
  have := Z.over hf k (by decide)
  norm_num at this
  exact this

theorem miss (r : Rates inst φ) (hv : v ∈ Z.A.V) (i : I) :
    ∃ w, Z.A.Adj v w ∧ i ∉ w.items := by
  by_contra! h
  obtain ⟨w,e⟩ := incident hv
  obtain ⟨B,k⟩ := Z.blast e
  have b := k.cover (Subset.rfl : w.items ⊆ w.items)
    (fun u hu => ⟨i,h u hu,h w e⟩)
  exact (Z.one r.nn b).not_ge (r.bundle w (Z.ready.thin w e.right))

theorem unequal (r : Rates inst φ) (e : Z.A.Adj v w) : v.items ≠ w.items := by
  intro he
  obtain ⟨B,k⟩ := Z.blast e
  have b := k.batch
  rw [he,union_idempotent] at b
  exact (Z.one r.nn b).not_ge (r.bundle w (Z.ready.thin w e.right))
end StoppedState

structure Pair (v : Bundle inst 1) (a b : I) : Prop where
  ne : a ≠ b
  eq : v.items = {a,b}

namespace Pair
variable (t : Pair v a b)
include t
theorem left : a ∈ v.items := by simp [t.eq]
theorem right : b ∈ v.items := by simp [t.eq]
theorem symm : Pair v b a := ⟨t.ne.symm, t.eq.trans (pair_comm _ _)⟩
theorem mem {x : I} : x ∈ v.items ↔ x = a ∨ x = b := by simp [t.eq]
theorem card : v.items.card = 2 := by simp [t.eq,t.ne]
theorem sum (φ : I → ℝ) : mass φ v.items = φ a + φ b := t.eq ▸ mass_pair φ t.ne
theorem ge : 1 ≤ inst.val a + inst.val b := v.one.trans_eq (t.sum _)
theorem eq_of_both (ha : a ∈ w.items) (hb : b ∈ w.items) : w.items = v.items :=
  w.eq_of_ge (by rw [t.eq]; exact insert_subset ha (singleton_subset_iff.mpr hb)) v.one
theorem side (e : A.Adj v w) : a ∈ w.items ∨ b ∈ w.items := by
  obtain ⟨i,hi,hj⟩ := e.meet
  rcases t.mem.mp hi with rfl|rfl
  · exact .inl hj
  · exact .inr hj
theorem union (hb : b ∈ w.items) : v.items ∪ w.items = insert a w.items := by
  rw [t.eq,insert_union,singleton_union,insert_eq_of_mem hb]
end Pair

theorem pair_of_two (hc : v.items.card = 2) (ha : a ∈ v.items) : ∃ b, Pair v a b := by
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (v.items.erase a).card = 1 by
    rw [card_erase_of_mem ha,hc])
  have h : b ∈ v.items.erase a := by simp [hb]
  exact ⟨b,(mem_erase.mp h).1.symm,by rw [← hb,insert_erase ha]⟩

def Family (A : State inst) (q : P) (K : Finset I) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∃ v ∈ A.V, v.player = q ∧ Pair v a b

variable {q : P} {K D : Finset I} {x y : I}
theorem Family.sub (t : Family A q K) (h : D ⊆ K) : Family A q D :=
  fun _ ha _ hb => t _ (h ha) _ (h hb)
theorem Family.up (t : Family B q K) (h : State.Sub A B) : Family A q K := by
  intro a ha b hb hn
  obtain ⟨v,hv,hp,hv'⟩ := t a ha b hb hn
  exact ⟨v,h.verts hv,hp,hv'⟩

theorem Family.keep (t : Family A q K) (e : Shot A B v w) (hv : v.player = q)
    (h : D ⊆ K) (hd : ∀ i ∈ D, i ∉ w.items) : Family B q D := by
  intro a ha b hb hn
  obtain ⟨u,hu,hp,r⟩ := t _ (h ha) _ (h hb) hn
  refine ⟨u,e.keep hu (hp.trans hv.symm) ?_,hp,r⟩
  intro i hi
  rcases r.mem.mp hi with rfl | rfl
  · exact hd _ ha
  · exact hd _ hb

namespace StoppedState
variable (Z : StoppedState inst Q φ)

theorem pair_one (r : Rates inst φ) (h : State.Sub Z.A A) (t : Pair v a b)
    (e : A.Adj v w) (hb : b ∈ w.items) : a ∉ w.items :=
  fun ha => Z.unequal r (h.adj e) (t.eq_of_both ha hb).symm

theorem through (r : Rates inst φ) (hv : v ∈ Z.A.V) (t : Pair v a b) :
    ∃ w, Z.A.Adj v w ∧ b ∈ w.items ∧ a ∉ w.items := by
  obtain ⟨w,e,ha⟩ := Z.miss r hv a
  exact ⟨w,e,(t.side e).resolve_left ha,ha⟩

theorem pair_neighborhood (r : Rates inst φ) (hv : v ∈ Z.A.V) (t : Pair v a b) :
    (∀ w, Z.A.Adj v w → (v.items ∩ w.items).card = 1) ∧
    (∃ w, Z.A.Adj v w ∧ a ∈ w.items ∧ b ∉ w.items) ∧
    (∃ w, Z.A.Adj v w ∧ b ∈ w.items ∧ a ∉ w.items) := by
  refine ⟨fun w e => ?_,Z.through r hv t.symm,Z.through r hv t⟩
  rcases t.side e with h|h
  · have hn := Z.pair_one r (.refl _) t.symm e h
    rw [t.eq]
    simp [insert_inter_of_mem h,hn]
  have hn := Z.pair_one r (.refl _) t e h
  rw [t.symm.eq]
  simp [insert_inter_of_mem h,hn]

theorem direction (r : Rates inst φ) (h : State.Sub Z.A A) (hv : v ∈ A.V) (t : Pair v a b) :
    ∃ B w, Shot A B v w ∧ ((b ∈ w.items ∧ a ∉ w.items) ∨
      (a ∈ w.items ∧ b ∉ w.items ∧ Batch A B 1 w.items)) := by
  obtain ⟨C,hc,k⟩ := A.prune (fun u w => u = v ∧ b ∈ w.items)
  by_cases he : ∃ w, C.Adj v w ∧ b ∈ w.items
  · obtain ⟨w,e,hb⟩ := he
    obtain ⟨B,be⟩ := k v w e ⟨rfl,hb⟩
    exact ⟨B,w,⟨C,hc,be⟩,.inl ⟨hb,Z.pair_one r (h.trans hc.sub) t e hb⟩⟩
  have left (u) (e : C.Adj v u) : a ∈ u.items :=
    (t.side e).resolve_right (fun hb => he ⟨u,e,hb⟩)
  obtain ⟨B,w,D,hd,be⟩ := force (show v ∈ C.V from hc.zero.symm ▸ hv)
  have hw := hd.sub.adj be.adj
  have bt := be.cover (Subset.rfl : w.items ⊆ w.items)
    (fun u hu => ⟨a,left u (hd.sub.adj hu),left w hw⟩)
  have hr := hc.trans hd
  refine ⟨B,w,⟨D,hr,be⟩,.inr ⟨left w hw,fun hb => he ⟨w,hw,hb⟩,
    hr.trans bt.run,?_⟩⟩
  rw [← hr.zero]
  exact bt.hit

/-- A neighbor of a family pair meets the family just at the shared item. -/
theorem restriction (r : Rates inst φ) (h : State.Sub Z.A A) (t : Family Z.A q K)
    (hp : v.player = q) (hv : v.items ⊆ K) (e : A.Adj v w) (hi : i ∈ v.items)
    (hw : i ∈ w.items) (tv : v.items.card = 2) :
    ∀ j ∈ K, j ≠ i → j ∉ w.items := by
  intro j hj hn hj'
  obtain ⟨u,hu,hq,tu⟩ := t j hj i (hv hi) hn
  have he := tu.eq_of_both hj' hw
  have ev := h.adj e
  obtain ⟨B,k⟩ := Z.blast ev
  have hb := k.shot.same hu (fun h' => Z.unequal r ev
    (by rw [← h',he])) (hq.trans hp.symm) (fun e' => Z.unequal r e' he)
  obtain ⟨C,z,ez⟩ := force hb
  have b := k.batch.trans ez.batch
  have hz := k.sub.verts ez.adj.right
  obtain ⟨a,s⟩ := pair_of_two tv hi
  obtain ⟨d,hd,hd'⟩ := ez.adj.meet
  have c' := r.nn.shared hd hd'
  have hv' := Z.ready.thin v ev.left
  have hu' := Z.ready.thin u hu
  have hh : mass φ u.items ≤ φ d + 13 / 2 := by
    obtain ⟨y,ty⟩ := pair_of_two tu.card hd
    rw [ty.sum]
    exact add_le_add le_rfl (r.item _ (hu' _ ty.right))
  have hm := Z.two r.nn b
  rw [he,union_assoc,← union_assoc u.items,union_idempotent] at hm
  have c''' := r.nn.shared s.left (mem_union_left z.items tu.right)
  rw [s.sum] at c'''
  linarith only [c',c''',hm,hh,r.bundle z (Z.ready.thin _ hz),r.item a (hv' a s.right)]

theorem discard (r : Rates inst φ) (h : State.Sub Z.A A) (t : Family A q K)
    (hp : v.player = q) (ha : a ∈ K) (hb : b ∈ K) (tv : Pair v a b)
    (e : Shot A B v w) (hw : b ∈ w.items) : Family B q (K.erase b) := by
  have hs : v.items ⊆ K := by rw [tv.eq]; exact insert_subset ha (singleton_subset_iff.mpr hb)
  have he := Z.restriction r h (t.up h) hp hs e.adj tv.right hw tv.card
  exact t.keep e hp (erase_subset _ _) fun j hj => he _ (mem_erase.mp hj).2 (mem_erase.mp hj).1

/-- With only neighbor costs on the books and x as the one extra item, an
    omission through j would immediately pay for the accumulated batch. -/
theorem prescribe (r : Rates inst φ) (k : Batch Z.A A n (insert x S))
    (hs : mass φ S ≤ 13 * n) (hv : v ∈ A.V) (tv : Pair v x i) :
    ∃ B w, Shot A B v w ∧ i ∈ w.items ∧ x ∉ w.items := by
  obtain ⟨B,w,e,h⟩ := Z.direction r k.run.sub hv tv
  rcases h with hh | ⟨hx,_,b⟩
  · exact ⟨B,w,e,hh⟩
  have c := k.trans b
  rw [insert_union,insert_eq_of_mem (mem_union_right S hx)] at c
  have h' := Z.over r.nn c (by omega)
  push_cast at h'
  linarith only [h',hs,r.nn.union S w.items,r.bundle w
    (Z.ready.thin _ (k.run.sub.verts e.adj.right))]

end StoppedState

/-- w i records the neighbor discarding i. -/
def Neighbors (A : State inst) (D : Finset I) (w : I → Finset I) : Prop :=
  ∀ i ∈ D, ∃ v ∈ A.V, w i = v.items ∧ i ∈ v.items

theorem Neighbors.add {w' : I → Finset I} (h : Neighbors A D w') (hi : i ∉ D)
    (hv : v ∈ A.V) (he : i ∈ v.items) :
    let w := Function.update w' i v.items
    Neighbors A (insert i D) w ∧ (insert i D).biUnion w = v.items ∪ D.biUnion w' := by
  intro w
  have hh (j) (hj : j ∈ D) : w j = w' j := Function.update_of_ne
    (show j ≠ i from fun h => hi (h ▸ hj)) _ _
  refine ⟨?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact ⟨v,hv,by simp [w],he⟩
    rw [hh _ hj]
    exact h _ hj
  · rw [biUnion_insert,show w i = v.items from Function.update_self ..]
    exact congrArg (v.items ∪ ·) (biUnion_congr rfl hh)

omit [Fintype I] in
theorem NN.bi {φ : I → ℝ} (h : NN φ) (D : Finset I) (w : I → Finset I) :
    mass φ (D.biUnion w) ≤ ∑ i ∈ D, mass φ (w i) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (h.union _ _).trans (add_le_add le_rfl ih)

theorem Neighbors.total {w : I → Finset I} (h : Neighbors A D w)
    (r : Rates inst φ) (ht : ∀ v ∈ A.V, Thin inst v.items) :
    mass φ (D.biUnion w) ≤ 13 * D.card := by
  refine (r.nn.bi _ _).trans ?_
  have he : ∀ i ∈ D, mass φ (w i) ≤ 13 := by
    intro i hi
    obtain ⟨v,hv,hv',_⟩ := h i hi
    rw [hv']
    exact r.bundle _ (ht v hv)
  simpa [mul_comm] using sum_le_sum he

/-- The actual sequence leaving x last. Each step explodes the pair xi
    of player q through a fresh i and records that neighbor's items. -/
inductive FamilyShots (A : State inst) (q : P) (x : I) :
    Finset I → State inst → (I → Finset I) → Prop
  | empty : FamilyShots A q x ∅ A (fun _ => ∅)
  | step {D : Finset I} {B C : State inst} {w : I → Finset I} {i : I} {v z : Bundle inst 1}
      (prev : FamilyShots A q x D B w) (fresh : i ∉ D)
      (hp : v.player = q) (pair : Pair v x i) (e : Shot B C v z)
      (hit : i ∈ z.items) (miss : x ∉ z.items) :
      FamilyShots A q x (insert i D) C (Function.update w i z.items)

theorem FamilyShots.cover {z : I → Finset I} (s : FamilyShots A q x D B z) :
    Neighbors A D z ∧ Batch A B D.card (insert x (D.biUnion z)) := by
  induction s with
  | empty => exact ⟨by simp [Neighbors],⟨.refl _,fun _ hv hn => (hn hv).elim⟩⟩
  | @step D B C w i v u _ hi _ tv e hz _ ih =>
    obtain ⟨hw,k⟩ := ih
    obtain ⟨hw',he⟩ := hw.add hi (k.run.sub.verts e.adj.right) hz
    have b := k.trans e.batch
    rw [tv.union hz,insert_union,union_insert,insert_idem,union_comm (D.biUnion w)] at b
    refine ⟨hw',?_⟩
    rw [card_insert_of_notMem hi,he]
    exact b

theorem StoppedState.family_steps (Z : StoppedState inst Q φ) (r : Rates inst φ)
    (t : Family Z.A q K) (hx : x ∈ K) (hd : D ⊆ K.erase x) :
    ∃ B w, FamilyShots Z.A q x D B w ∧ Family B q (K \ D) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨Z.A,_,.empty,by simpa⟩
  | @insert i D hi ih =>
    obtain ⟨A,w,prev,s⟩ := ih ((subset_insert _ _).trans hd)
    obtain ⟨hw,k⟩ := prev.cover
    obtain ⟨hne,hi'⟩ := mem_erase.mp (hd (mem_insert_self i D))
    have hx' : x ∈ K \ D := mem_sdiff.mpr ⟨hx,fun h => (mem_erase.mp
      (hd (mem_insert_of_mem h))).1 rfl⟩
    have hi'' := mem_sdiff.mpr ⟨hi',hi⟩
    obtain ⟨v,hv,hp,tv⟩ := s _ hx' _ hi'' hne.symm
    obtain ⟨B,z,e,hz,hn⟩ := Z.prescribe r k (hw.total r Z.ready.thin) hv tv
    refine ⟨B,_,prev.step hi hp tv e hz hn,?_⟩
    have hh := Z.discard r k.run.sub s hp hx' hi'' tv e hz
    rwa [show K \ insert i D = (K \ D).erase i by ext; simp; tauto]

theorem StoppedState.family_last (Z : StoppedState inst Q φ) (r : Rates inst φ)
    (t : Family Z.A q K) (hx : x ∈ K) :
    ∃ B w, FamilyShots Z.A q x (K.erase x) B w ∧ Neighbors Z.A (K.erase x) w ∧
      Batch Z.A B (K.card - 1) (insert x ((K.erase x).biUnion w)) := by
  obtain ⟨B,w,s,_⟩ := Z.family_steps r t hx (Subset.rfl : K.erase x ⊆ _)
  obtain ⟨hw,k⟩ := s.cover
  rw [card_erase_of_mem hx] at k
  exact ⟨B,w,s,hw,k⟩

theorem StoppedState.family_any (Z : StoppedState inst Q φ) (r : Rates inst φ)
    {A : State inst} {K : Finset I} (h : State.Sub Z.A A) (t : Family A q K) (hk : K.Nonempty) :
    ∃ B x w, x ∈ K ∧ Neighbors Z.A (K.erase x) w ∧
      Batch A B (K.card - 1) (insert x ((K.erase x).biUnion w)) := by
  obtain ⟨a,ha⟩ := hk
  rcases (K.erase a).eq_empty_or_nonempty with he | ⟨b,hb⟩
  · have hc := card_erase_of_mem ha
    rw [he,card_empty] at hc
    rw [← hc]
    exact ⟨A,a,fun _ => ∅,ha,by simp [Neighbors,he],⟨.refl _,fun _ hv hn => (hn hv).elim⟩⟩
  obtain ⟨hne,hb⟩ := mem_erase.mp hb
  obtain ⟨v,hv,hp,tv⟩ := t _ ha _ hb hne.symm
  obtain ⟨B,w,e⟩ := force hv
  have hl : ∃ i ∈ K, ∃ j ∈ K, i ∈ w.items ∧ j ≠ i ∧ Family B q (K.erase i) := by
    rcases tv.side e.adj with hw|hw
    · exact ⟨a,ha,b,hb,hw,hne,Z.discard r h t hp hb ha tv.symm e hw⟩
    exact ⟨b,hb,a,ha,hw,hne.symm,Z.discard r h t hp ha hb tv e hw⟩
  obtain ⟨i,hi,j,hj,hw,hn,tk⟩ := hl
  have hk' : (K.erase i).Nonempty := ⟨j,mem_erase.mpr ⟨hn,hj⟩⟩
  obtain ⟨C,x,z,hx,hz,k⟩ := Z.family_any r (h.trans e.batch.run.sub) tk hk'
  obtain ⟨hxi,hx⟩ := mem_erase.mp hx
  obtain ⟨hz',he⟩ := hz.add (show i ∉ (K.erase i).erase x from
    fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl) (h.verts e.adj.right) hw
  rw [show insert i ((K.erase i).erase x) = K.erase x by
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨hxi.symm,hi⟩)]] at hz' he
  refine ⟨C,x,_,hx,hz',?_⟩
  have b' := e.batch.trans k
  rw [show K.card - 1 = 1 + ((K.erase i).card - 1) by
    have := card_pos.mpr hk'
    rw [card_erase_of_mem hi] at *
    omega,he]
  -- The first pair need not be paid again. Its other item is either last or discarded later.
  have hs : K.erase i ⊆ insert x (((K.erase i).erase x).biUnion z) := by
    intro y hy
    by_cases hxy : y = x
    · simp [hxy]
    have hm := mem_erase.mpr ⟨hxy,hy⟩
    obtain ⟨u,_,hu,hu'⟩ := hz y hm
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨y,hm,hu.symm ▸ hu'⟩)
  rw [union_insert] at b'
  apply b'.mono
  have sub : v.items ⊆ K := by rw [tv.eq]; exact insert_subset ha (singleton_subset_iff.mpr hb)
  intro y hy
  rcases mem_insert.mp hy with rfl|hy
  · exact mem_insert_self _ _
  rcases mem_union.mp hy with h'|h'
  · rcases mem_union.mp h' with hv'|hw'
    · by_cases hyi : y = i
      · exact mem_insert_of_mem (mem_union_left _ (hyi.symm ▸ hw))
      rcases mem_insert.mp (hs (mem_erase.mpr ⟨hyi,sub hv'⟩)) with rfl|h''
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_union_right _ h'')
    exact mem_insert_of_mem (mem_union_left _ hw')
  exact mem_insert_of_mem (mem_union_right _ h')
termination_by K.card
decreasing_by exact card_lt_card (erase_ssubset hi)

end SantaClausGap
