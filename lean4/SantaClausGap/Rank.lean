module

public import SantaClausGap.Batches
public import Mathlib.Combinatorics.Hall.Finite

/-! Simultaneous assignment, ABM masses and the terminal packing theorem. -/

@[expose] public section

noncomputable section
open Finset
namespace SantaClausGap
open State

variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
  {inst : Instance P I} {p : PriceParams} {a b c i j k x y : I} {S K D U : Finset I}
  {A B C : State inst} {v w u z : Bundle inst 1} {Q : Finset P} {q : P}
  {n : ℕ} {Z : StoppedState inst Q (f p inst)}
open Column

variable {X : Packing A} {d e : Column inst}

/-! A finite full-column-rank matrix has a left inverse, and Hall's
inequalities follow by restricting both columns and their joint support. -/

section Matrix
variable {J E : Type*} [DecidableEq J] [Fintype E] [DecidableEq E]
  {s : Finset J} {M : J → E → ℝ}

def FullRank (s : Finset J) (M : J → E → ℝ) :=
  ∀ g : J → ℝ, (∀ i, ∑ d ∈ s, M d i * g d = 0) → ∀ d ∈ s, g d = 0

omit [Fintype E] [DecidableEq E] in
theorem FullRank.sub (h : FullRank s M) {t : Finset J} (ht : t ⊆ s) : FullRank t M := by
  intro g hg d hd
  have hn := h (fun j => if j ∈ t then g j else 0) (fun i => by
    simp only [mul_ite,mul_zero,sum_ite_mem,inter_eq_right.mpr ht,hg]) d (ht hd)
  simpa [hd] using hn

omit [Fintype E] [DecidableEq E] in
theorem FullRank.independent (h : FullRank s M) :
    LinearIndependent ℝ (fun d : s => M d) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg d
  let f (j : J) := if hj : j ∈ s then g ⟨j,hj⟩ else 0
  have eq (x : s) : f x = g x := dite_eq_left x.property
  have he (i : E) : ∑ j ∈ s, M j i * f j = 0 := by
    rw [← sum_attach s]
    have hi := congrFun hg i
    simp at hi
    simpa [eq,mul_comm] using hi
  exact (eq d).symm.trans (h f he d d.property)

theorem FullRank.coord (h : FullRank s M) (d : J) (hd : d ∈ s) :
    ∃ y : E → ℝ, ∀ e ∈ s, ∑ i, M e i * y i = if e = d then 1 else 0 := by
  classical
  let L := Fintype.linearCombination ℝ (fun d : s => M d)
  have hi : Function.Injective L := linearIndependent_iff_injective_fintypeLinearCombination.mp
    h.independent
  obtain ⟨B,hB⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let D : s := ⟨d,hd⟩
  refine ⟨fun i => B (Pi.single i 1) D,?_⟩
  intro e he
  let u : s := ⟨e,he⟩
  have hu : L (Pi.single u 1) = M e := by
    simp [L,Fintype.linearCombination_apply,Pi.single_apply,ite_smul,u]
  have heq : ∑ i, M e i • (Pi.single i 1 : E → ℝ) = M e := by
    ext i
    simp [Pi.single_apply]
  have hb := LinearMap.congr_fun hB (Pi.single u 1)
  rw [LinearMap.comp_apply,hu,← heq,map_sum] at hb
  have hy := congrFun hb D
  simp [Pi.single_apply,D,u] at hy
  simpa only [eq_comm] using hy

theorem FullRank.matching [Fintype J] (h : FullRank s M) [Nonempty E] :
    ∃ f : J → E, Set.InjOn f ↑s ∧ ∀ d ∈ s, M d (f d) ≠ 0 := by
  classical
  let N (d : s) := univ.filter fun i => M d i ≠ 0
  have hall (t : Finset s) : t.card ≤ (t.biUnion N).card := by
    let r := t.biUnion N
    have hi := h.independent.comp (fun j : t => j.val) Subtype.val_injective
    have hl : LinearIndependent ℝ (fun j : t => fun i : r => M j.val i) := by
      apply Fintype.linearIndependent_iff.mpr
      intro g hg
      apply Fintype.linearIndependent_iff.mp hi g
      ext i
      by_cases hm : i ∈ r
      · simpa
          using congrFun hg (⟨i,hm⟩ : r)
      have hz (j : t) : M j.val i = 0 := by
        by_contra hn
        exact hm (mem_biUnion.mpr ⟨j.val,j.property,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
      simp [hz]
    simpa only [Module.finrank_pi,Fintype.card_coe] using hl.fintype_card_le_finrank
  obtain ⟨g,hg,hn⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  let f (j : J) := if hj : j ∈ s then g ⟨j,hj⟩ else Classical.arbitrary E
  have eq {j} (hj : j ∈ s) : f j = g ⟨j,hj⟩ := dite_eq_left hj
  refine ⟨f,fun j hj k hk e => ?_,fun d hd => ?_⟩
  · rw [eq hj,eq hk] at e
    exact congrArg Subtype.val (hg e)
  rw [eq hd]
  exact (mem_filter.mp (hn ⟨d,hd⟩)).2

end Matrix

namespace Packing
variable (X : Packing A)

def edges := X.support.filter fun d => d.items.card = 2
def others := X.support.filter fun d => d.items.card ≠ 2

open scoped Classical in
def matrix (d : Column inst) (i : I) := if X.Tight i then inc i d else 0

theorem rank_of_extreme (h : X.Extreme) : FullRank X.support X.matrix := by
  classical
  intro g hg d hd
  let f (e : Column inst) := if e ∈ X.support then g e else 0
  have he : ∀ i, X.Tight i → load f i = 0 := by
    intro i hi
    simpa only [load,f,mul_ite,mul_zero,Fintype.sum_extend_by_zero,matrix,ite_eq_left hi]
      using hg i
  simpa [f,hd] using h f (fun e hn => ite_eq_right hn) he d

theorem distinct (h : X.Extreme) (hd : d ∈ X.support) (he : e ∈ X.support)
    (hs : d.items = e.items) : d = e := by
  have hv : X.matrix d = X.matrix e := by ext; simp [matrix,inc,hs]
  exact congrArg Subtype.val ((X.rank_of_extreme h).independent.injective
    (a₁ := (⟨d,hd⟩ : X.support)) (a₂ := (⟨e,he⟩ : X.support)) hv)

def Edge (i j : I) : Prop := ∃ d ∈ X.edges, d.items = {i,j}
abbrev Path := Relation.EqvGen X.Edge

open scoped Classical in
def block (i : I) := univ.filter fun j => X.Path i j

theorem mem_block : j ∈ X.block i ↔ X.Path i j := by simp [block]
theorem here (i : I) : i ∈ X.block i := X.mem_block.mpr (.refl _)
theorem same_block (h : j ∈ X.block i) : X.block j = X.block i := by
  have hp := X.mem_block.mp h
  ext x
  rw [mem_block,mem_block]
  exact ⟨fun h' => .trans _ _ _ hp h',fun h' => .trans _ _ _ (.symm _ _ hp) h'⟩

theorem edge_block (h : X.Edge i j) : X.block i = X.block j :=
  (X.same_block (X.mem_block.mpr (.rel _ _ h))).symm

/-- Extend the orthogonal complement by zero on slack rows. -/
structure Alt (w : I → ℝ) : Prop where
  slack : ∀ i, ¬ X.Tight i → w i = 0
  flip : ∀ i j, X.Edge i j → w i = -w j

variable {X} {g l : I → ℝ}
theorem Alt.abs (h : X.Alt g) (hp : X.Path i j) : |g i| = |g j| := by
  induction hp with
  | rel i j e => rw [h.flip i j e,abs_neg]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

theorem Alt.cross (h : X.Alt g) (h' : X.Alt l) (hp : X.Path i j) :
    g i * l i = g j * l j := by
  induction hp with
  | rel i j e => rw [h.flip i j e,h'.flip i j e,neg_mul_neg]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

variable (X)

structure Coloring (K : Finset I) (g : I → ℝ) : Prop where
  component : ∃ i, K = X.block i
  alt : X.Alt g
  unit : ∀ i ∈ K, |g i| = 1
  off : ∀ i ∉ K, g i = 0

open scoped Classical in
def trees := univ.filter fun K => ∃ g, X.Coloring K g

open scoped Classical in
def sign (K : Finset I) : I → ℝ :=
  if h : ∃ g, X.Coloring K g then Classical.choose h else 0

variable {X}
theorem color (hk : K ∈ X.trees) : X.Coloring K (X.sign K) := by
  classical
  have he := (mem_filter.mp hk).2
  rw [sign,dite_eq_left he]
  exact Classical.choose_spec he

theorem block_eq (hk : K ∈ X.trees) (hi : i ∈ K) : X.block i = K := by
  obtain ⟨j,rfl⟩ := (color hk).component
  exact X.same_block hi

theorem sign_ne (hk : K ∈ X.trees) (hi : i ∈ K) : X.sign K i ≠ 0 :=
  fun he => by simpa [he] using (color hk).unit _ hi

theorem tree_tight (hk : K ∈ X.trees) (hi : i ∈ K) : X.Tight i :=
  by_contra fun h => sign_ne hk hi ((color hk).alt.slack _ h)

theorem Alt.good (h : X.Alt g) (hi : g i ≠ 0) : X.block i ∈ X.trees := by
  classical
  let l (j : I) := if j ∈ X.block i then g j / g i else 0
  refine mem_filter.mpr ⟨mem_univ _,l,⟨i,rfl⟩,⟨?_,?_⟩,?_,fun _ hn => ite_eq_right hn⟩
  · intro j hj
    simp [l,h.slack _ hj]
  · intro a b he
    have eq : a ∈ X.block i ↔ b ∈ X.block i := by
      rw [mem_block,mem_block]
      exact ⟨fun p => .trans _ _ _ p (.rel _ _ he),fun p =>
        .trans _ _ _ p (.symm _ _ (.rel _ _ he))⟩
    by_cases hb : b ∈ X.block i <;> simp [l,eq,h.flip _ _ he,neg_div,hb]
  intro j hj
  rw [show l j = g j / g i from ite_eq_left hj,abs_div,← h.abs (X.mem_block.mp hj),
    div_self (abs_ne_zero.mpr hi)]

theorem sign_independent (X : Packing A) : FullRank X.trees X.sign := by
  intro a ha K hk
  obtain ⟨i,hi⟩ := (color hk).component
  have hm : i ∈ K := hi.symm ▸ X.here i
  have h := ha i
  rw [sum_eq_single_of_mem K hk] at h
  · exact (mul_eq_zero.mp h).resolve_left (sign_ne hk hm)
  intro T ht hn
  rw [(color ht).off i (fun hh => hn ((block_eq ht hh).symm.trans hi.symm)),zero_mul]

/-- Every vector perpendicular to the positive pairs is a linear combination
of the disjoint sign vectors. -/
theorem sign_span (h : X.Alt g) :
    ∃ a : Finset I → ℝ, ∀ i, ∑ K ∈ X.trees, X.sign K i * a K = g i := by
  classical
  have coeff (K : Finset I) : ∃ a : ℝ, K ∈ X.trees → ∀ i ∈ K, X.sign K i * a = g i := by
    by_cases hk : K ∈ X.trees
    · obtain ⟨j,hj⟩ := (color hk).component
      refine ⟨g j * X.sign K j,fun _ i hi => ?_⟩
      have hp := X.mem_block.mp (show i ∈ X.block j from hj ▸ hi)
      rw [h.cross (color hk).alt hp]
      have hs := (color hk).unit i hi
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hs with he|he <;> rw [he] <;> ring
    exact ⟨0,fun he => (hk he).elim⟩
  choose a ha using coeff
  refine ⟨a,fun i => ?_⟩
  by_cases hk : X.block i ∈ X.trees
  · rw [sum_eq_single_of_mem _ hk]
    · exact ha _ hk i (X.here i)
    intro K he hn
    rw [(color he).off i (fun hi => hn (block_eq he hi).symm),zero_mul]
  rw [show g i = 0 from by_contra (fun hn => hk (h.good hn))]
  exact sum_eq_zero fun K he => by
    rw [(color he).off i (fun hi => hk ((block_eq he hi).symm ▸ he)),zero_mul]

theorem inc_dot (d : Column inst) (g : I → ℝ) :
    ∑ i, inc i d * g i = mass g d.items := by simp [inc,mass]

theorem edge_card (hd : d ∈ X.edges) : d.items.card = 2 := (mem_filter.mp hd).2
theorem edge_mem (hd : d ∈ X.edges) : d ∈ X.support := (mem_filter.mp hd).1
theorem other_mem (hd : d ∈ X.others) : d ∈ X.support := (mem_filter.mp hd).1
theorem other_card (hd : d ∈ X.others) : d.items.card ≠ 2 := (mem_filter.mp hd).2

theorem edge_ne (h : X.Edge i j) : i ≠ j := by
  obtain ⟨d,hd,he⟩ := h
  exact fun hij => by simpa [he,hij] using edge_card hd

theorem Alt.pair_zero (ha : X.Alt g) (hd : d ∈ X.edges) : mass g d.items = 0 := by
  obtain ⟨i,j,hn,he⟩ := card_eq_two.mp (edge_card hd)
  rw [he,mass_pair _ hn,ha.flip _ _ ⟨d,hd,he⟩,neg_add_cancel]

def signed (X : Packing A) (d : Column inst) (K : Finset I) :=
  mass (X.sign K) d.items

/-- A coordinate functional for a non-pair annihilates every pair. -/
theorem alternating_dual (h : X.Extreme) (hd : d ∈ X.others) :
    ∃ g, X.Alt g ∧ ∀ e ∈ X.support, mass g e.items = if e = d then 1 else 0 := by
  classical
  obtain ⟨y,hy⟩ := (X.rank_of_extreme h).coord d (other_mem hd)
  let g (i : I) := if X.Tight i then y i else 0
  have hg (e) (he : e ∈ X.support) : mass g e.items = if e = d then 1 else 0 := by
    rw [← inc_dot,← hy e he]
    apply sum_congr rfl
    intro i _
    by_cases ht : X.Tight i <;> simp [matrix,g,ht]
  refine ⟨g,⟨fun i hn => ite_eq_right hn,?_⟩,hg⟩
  intro i j hij
  have hn := edge_ne hij
  obtain ⟨e,he,he'⟩ := hij
  have hy' := hg e (edge_mem he)
  have hne : e ≠ d := fun h' => other_card hd (h' ▸ edge_card he)
  rw [he',mass_pair _ hn,ite_eq_right hne] at hy'
  exact eq_neg_of_add_eq_zero_left hy'

theorem signed_rank (h : X.Extreme) : FullRank X.others X.signed := by
  intro b hb d hd
  obtain ⟨g,hg,hu⟩ := alternating_dual h hd
  obtain ⟨a,ha⟩ := sign_span hg
  have he (e : Column inst) : ∑ K ∈ X.trees, X.signed e K * a K = mass g e.items := by
    simp only [signed,mass,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => ha i
  have hz : ∑ K ∈ X.trees, (∑ e ∈ X.others, X.signed e K * b e) * a K = 0 := by simp [hb]
  simp only [sum_mul] at hz
  rw [sum_comm] at hz
  have hh (e) (he' : e ∈ X.others) :
      ∑ K ∈ X.trees, X.signed e K * b e * a K = if e = d then b e else 0 := by
    simp_rw [mul_right_comm (X.signed e _) (b e),← sum_mul,he,hu e (other_mem he')]
    simp [ite_mul]
  rw [sum_congr rfl hh] at hz
  simpa [hd] using hz

/-- A simultaneous selection with nonzero signed evaluation. -/
theorem tree_selection (h : X.Extreme) :
    ∃ f : Column inst → Finset I, Set.InjOn f ↑X.others ∧
      ∀ d ∈ X.others, f d ∈ X.trees ∧ X.signed d (f d) ≠ 0 ∧
        ∃ i ∈ d.items, i ∈ f d := by
  obtain ⟨f,hf,hn⟩ := (signed_rank h).matching
  refine ⟨f,hf,fun d hd => ?_⟩
  have hk : f d ∈ X.trees := by
    classical
    by_contra hh
    have he : ¬∃ g, X.Coloring (f d) g := fun hg =>
      hh (mem_filter.mpr ⟨mem_univ _,hg⟩)
    exact hn d hd (by simp [signed,sign,he,mass])
  refine ⟨hk,hn d hd,?_⟩
  by_contra! he
  exact hn d hd (sum_eq_zero fun i hi => (color hk).off i (he i hi))

/-- Delete one root row in each selected component. The alternating
relation recovers that row from all other rows of the component. -/
theorem orient [Nonempty I] (h : X.Extreme) (S : Finset I)
    (good : ∀ i ∈ S, X.block i ∈ X.trees)
    (sep : ∀ i ∈ S, ∀ j ∈ S, X.block i = X.block j → i = j) :
    ∃ f : Column inst → I, Set.InjOn f ↑X.edges ∧
      ∀ d ∈ X.edges, f d ∉ S ∧ X.Tight (f d) ∧ f d ∈ d.items := by
  classical
  let M (d : Column inst) (i : I) := if i ∈ S then 0 else X.matrix d i
  have hr : FullRank X.edges M := by
    intro a ha
    let b (i : I) := ∑ d ∈ X.edges, X.matrix d i * a d
    have hz (i : I) (hi : i ∉ S) : b i = 0 := by simpa [b,M,hi] using ha i
    apply ((X.rank_of_extreme h).sub (filter_subset _ _)) a
    intro i
    change b i = 0
    by_cases hi : i ∈ S
    · have hk := good i hi
      have he : ∑ j, X.sign (X.block i) j * b j = 0 := by
        simp only [b,mul_sum,← mul_assoc]
        rw [sum_comm]
        apply sum_eq_zero
        intro d hd
        rw [← sum_mul]
        have hl : ∑ j, X.sign (X.block i) j * X.matrix d j =
            ∑ j, inc j d * X.sign (X.block i) j := by
          apply sum_congr rfl
          intro j _
          by_cases ht : X.Tight j
          · simp [matrix,ht,mul_comm]
          simp [(color hk).alt.slack j ht]
        rw [hl,inc_dot,(color hk).alt.pair_zero hd,zero_mul]
      rw [sum_eq_single_of_mem i (mem_univ _)] at he
      · exact (mul_eq_zero.mp he).resolve_left (sign_ne hk (X.here i))
      intro j _ hn
      by_cases hj : j ∈ S
      · rw [(color hk).off j (fun hj' => hn (sep j hj i hi (X.same_block hj'))),zero_mul]
      rw [hz j hj,mul_zero]
    exact hz i hi
  obtain ⟨f,hf,he⟩ := hr.matching
  refine ⟨f,hf,fun d hd => ?_⟩
  have hx := he d hd
  simp [M,matrix,inc] at hx
  exact ⟨hx.1,hx.2.1,hx.2.2⟩

/-- The induced forest criterion. Together with connectedness (the block
condition) this says each all-tight bipartite component is a tree. -/
theorem tree_acyclic (h : X.Extreme) (hk : K ∈ X.trees) (hs : S ⊆ K) (hne : S.Nonempty) :
    (X.edges.filter fun d => d.items ⊆ S).card < S.card := by
  obtain ⟨i,hi⟩ := hne
  let : Nonempty I := ⟨i⟩
  obtain ⟨f,hf,he⟩ := orient h {i}
    (by simpa only [mem_singleton,forall_eq,block_eq hk (hs hi)] using hk)
    (by simp)
  have hl : (X.edges.filter fun d => d.items ⊆ S).card ≤ (S.erase i).card := by
    apply card_le_card_of_injOn f
    · intro d hd
      obtain ⟨hd,hd'⟩ := mem_filter.mp hd
      exact mem_erase.mpr ⟨by simpa using (he d hd).1,hd' (he d hd).2.2⟩
    exact hf.mono (filter_subset _ _)
  exact hl.trans_lt (card_lt_card (erase_ssubset hi))

structure Assignment (X : Packing A) where
  pick : Column inst → I
  inj : Set.InjOn pick ↑X.support
  tight : ∀ d ∈ X.support, X.Tight (pick d)
  mem : ∀ d ∈ X.support, pick d ∈ d.items
  tree : ∀ d ∈ X.others, X.block (pick d) ∈ X.trees ∧ X.signed d (X.block (pick d)) ≠ 0
  separate : ∀ d ∈ X.others, ∀ e ∈ X.others, X.block (pick d) = X.block (pick e) → d = e

theorem partition (hd : d ∈ X.support) : d ∈ X.edges ∨ d ∈ X.others := by
  by_cases he : d.items.card = 2
  · exact .inl (mem_filter.mpr ⟨hd,he⟩)
  exact .inr (mem_filter.mpr ⟨hd,he⟩)

theorem assignment [Nonempty I] (h : X.Extreme) : Nonempty X.Assignment := by
  classical
  obtain ⟨t,ht,hm⟩ := tree_selection h
  have hex (d : Column inst) : ∃ i, d ∈ X.others → i ∈ d.items ∧ i ∈ t d := by
    by_cases hd : d ∈ X.others
    · obtain ⟨i,hi⟩ := (hm d hd).2.2
      exact ⟨i,fun _ => hi⟩
    exact ⟨Classical.arbitrary I,fun h' => (hd h').elim⟩
  choose r hr using hex
  have eq {d} (hd : d ∈ X.others) := block_eq (hm d hd).1 (hr d hd).2
  have sep (d) (hd : d ∈ X.others) (e) (he : e ∈ X.others)
      (hs : X.block (r d) = X.block (r e)) : d = e :=
    ht hd he ((eq hd).symm.trans (hs.trans (eq he)))
  obtain ⟨f,hf,hp⟩ := orient h (X.others.image r) (by
    intro i hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    rw [eq hd]
    exact (hm d hd).1) (by
    intro i hi j hj hs
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    exact congrArg r (sep _ hd _ he hs))
  let g (d) := if d ∈ X.edges then f d else r d
  have go {d} (hd : d ∈ X.others) : g d = r d :=
    ite_eq_right fun he => other_card hd (edge_card he)
  have ge {d} (hd : d ∈ X.edges) : g d = f d := ite_eq_left hd
  have hne {d e} (hd : d ∈ X.edges) (he : e ∈ X.others) : g d ≠ g e := by
    rw [ge hd,go he]
    exact fun heq => (hp d hd).1 (mem_image.mpr ⟨e,he,heq.symm⟩)
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · intro d hd e he heq
    rcases partition hd with hd|hd <;> rcases partition he with he|he
    · rw [ge hd,ge he] at heq
      exact hf hd he heq
    · exact (hne hd he heq).elim
    · exact (hne he hd heq.symm).elim
    rw [go hd,go he] at heq
    exact sep d hd e he (congrArg _ heq)
  · intro d hd
    rcases partition hd with hd|hd
    · rw [ge hd]; exact (hp d hd).2.1
    rw [go hd]; exact tree_tight (hm d hd).1 (hr d hd).2
  · intro d hd
    rcases partition hd with hd|hd
    · rw [ge hd]; exact (hp d hd).2.2
    rw [go hd]; exact (hr d hd).1
  · intro d hd
    rw [go hd,eq hd]
    exact ⟨(hm d hd).1,(hm d hd).2.1⟩
  intro d hd e he
  rw [go hd,go he]
  exact sep _ hd _ he

end Packing

/-! Incidence accounting. -/

def touch (s : Finset (Column inst)) (i : I) := s.filter fun d => i ∈ d.items

theorem touch_sum (s : Finset (Column inst)) (f : I → Column inst → ℝ) :
    ∑ i, ∑ d ∈ touch s i, f i d = ∑ d ∈ s, ∑ i ∈ d.items, f i d := by
  simp only [touch,sum_filter]
  rw [sum_comm]
  simp

namespace Packing
variable (X : Packing A)

def big := X.others.filter fun d => price d = 1
def tris := X.others.filter fun d => price d ≠ 1
def E (i : I) := touch X.edges i
def L (i : I) := touch X.big i
def T (i : I) := touch X.tris i

def Pload (i : I) := mass X.wt (X.E i)
def Zload (i : I) := mass X.wt (X.L i)
def Rload (i : I) := mass X.wt (X.T i)

theorem sum_split (g : Column inst → ℝ) :
    ∑ d ∈ X.support, g d = (∑ d ∈ X.edges, g d) + (∑ d ∈ X.big, g d) +
      ∑ d ∈ X.tris, g d := by
  rw [add_assoc,big,tris,sum_filter_add_sum_filter_not,edges,others,sum_filter_add_sum_filter_not]

theorem loads (i : I) : load X.wt i = X.Pload i + X.Zload i + X.Rload i := by
  rw [load,← X.sum_support,X.sum_split]
  simp [Pload,Zload,Rload,E,L,T,touch,mass,inc,sum_filter]

theorem tight_eq (hi : X.Tight i) : X.Pload i + X.Zload i + X.Rload i = dynCap A i :=
  (X.loads i).symm.trans hi

variable {X}

theorem big_mem (hd : d ∈ X.big) : d ∈ X.others := (mem_filter.mp hd).1
theorem tri_mem (hd : d ∈ X.tris) : d ∈ X.others := (mem_filter.mp hd).1

theorem pair_col (hd : d ∈ X.edges) : ∃ v ∈ A.V, d = .inl v ∧ v.items.card = 2 := by
  have h := X.valid (edge_mem hd)
  have hc := edge_card hd
  cases d with
  | inl v => exact ⟨v,h.1,rfl,hc⟩
  | inr t => exact absurd (h.2.symm.trans hc) (by decide : (3 : ℕ) ≠ 2)

theorem big_col (hd : d ∈ X.big) : ∃ v ∈ A.V, d = .inl v ∧ 3 ≤ v.items.card := by
  have h := X.valid (other_mem (big_mem hd))
  have hc := other_card (big_mem hd)
  cases d with
  | inl v =>
    have h2 : 2 ≤ v.items.card := h.2.1
    change v.items.card ≠ 2 at hc
    exact ⟨v,h.1,rfl,by omega⟩
  | inr t => exact absurd (mem_filter.mp hd).2 (by norm_num [price])

theorem tri_col (hd : d ∈ X.tris) :
    ∃ q K, d = .inr (q,K) ∧ Tri A q K := by
  have h := X.valid (other_mem (tri_mem hd))
  cases d with
  | inl v => exact ((mem_filter.mp hd).2 rfl).elim
  | inr t => exact ⟨t.1,t.2,rfl,h⟩

theorem E_col (hd : d ∈ X.E i) : ∃ v ∈ A.V, ∃ j, d = .inl v ∧ Pair v i j := by
  obtain ⟨he,hi⟩ := mem_filter.mp hd
  obtain ⟨v,hv,rfl,hc⟩ := pair_col he
  obtain ⟨j,t⟩ := pair_of_two hc hi
  exact ⟨v,hv,j,rfl,t⟩

theorem L_col (hd : d ∈ X.L i) :
    ∃ v ∈ A.V, d = .inl v ∧ 3 ≤ v.items.card ∧ i ∈ v.items := by
  obtain ⟨he,hi⟩ := mem_filter.mp hd
  obtain ⟨v,hv,rfl,hc⟩ := big_col he
  exact ⟨v,hv,rfl,hc,hi⟩

theorem T_col (hd : d ∈ X.T i) : ∃ q K, d = .inr (q,K) ∧ Tri A q K ∧ i ∈ K := by
  obtain ⟨he,hi⟩ := mem_filter.mp hd
  obtain ⟨q,K,rfl,hc⟩ := tri_col he
  exact ⟨q,K,rfl,hc,hi⟩

theorem E_mem (hd : d ∈ X.E i) : d ∈ X.edges := (mem_filter.mp hd).1
theorem L_mem (hd : d ∈ X.L i) : d ∈ X.big := (mem_filter.mp hd).1
theorem T_mem (hd : d ∈ X.T i) : d ∈ X.tris := (mem_filter.mp hd).1

theorem val_split (X : Packing A) : X.val = mass X.wt X.edges + mass X.wt X.big +
    2 * mass X.wt X.tris := by
  rw [val,objective,← sum_support,sum_split]
  have hp (d) (hd : d ∈ X.edges) : price d * X.wt d = X.wt d := by
    obtain ⟨v,_,rfl,_⟩ := pair_col hd
    rw [price,one_mul]
  have hb (d) (hd : d ∈ X.big) : price d * X.wt d = X.wt d := by
    rw [(mem_filter.mp hd).2,one_mul]
  have ht (d) (hd : d ∈ X.tris) : price d * X.wt d = 2 * X.wt d := by
    obtain ⟨q,K,rfl,_⟩ := tri_col hd
    rfl
  rw [sum_congr rfl hp,sum_congr rfl hb,sum_congr rfl ht,← mul_sum]
  rfl

end Packing
open Packing

def floorCoeff (a : ℝ) : ℝ :=
  if a ≤ 1/3 then 27/40 else if a ≤ 1/2 then 3/2 else if a ≤ 2/3 then 16/9 else 9/4

theorem floor_bounds (a : ℝ) : 27/40 ≤ floorCoeff a ∧ floorCoeff a ≤ 9/4 := by
  unfold floorCoeff
  split_ifs <;> norm_num

theorem floor_mid {a : ℝ} (h : 1/3 < a) : 3/2 ≤ floorCoeff a := by
  unfold floorCoeff
  split_ifs <;> linarith

theorem floor_high {a : ℝ} (h : 1/2 < a) : 16/9 ≤ floorCoeff a := by
  unfold floorCoeff
  split_ifs <;> linarith

theorem floor_top {a : ℝ} (h : 2/3 < a) : floorCoeff a = 9/4 := by
  unfold floorCoeff
  split_ifs <;> linarith

def heavy (d : Column inst) : Prop := ∃ i ∈ d.items, 2/3 < inst.val i

open scoped Classical in
def rho (d : Column inst) : ℝ := if heavy d then 3/5 else 2/3

open scoped Classical in
def gamma (d : Column inst) (i : I) : ℝ :=
  if heavy d then if 2/3 < inst.val i then 9/4 else 27/40
  else if d.items.card = 3 then 16/9
  else if d.items.card = 6 then 8/9
  else if inst.val i ≤ 1/3 then 27/40
  else if d.items.card = 4 then 16/9 else 3/2

theorem terminal_cap (h : TerminalValues A) (hi : dynCap A i ≠ 1) :
    dynCap A i < 5/6 ∧ NonunitItem A i := by
  by_cases hn : NonunitItem A i
  · refine ⟨?_,hn⟩
    obtain ⟨v,hv,hc,hv'⟩ := hn
    rw [cap_large hv hc hv']
    have h3 : (3 : ℝ) ≤ v.items.card := by exact_mod_cast hc
    linarith only [((h.vertex v hv).2.2 i hv').2 hc,h3]
  exact (hi (ite_eq_right hn)).elim

theorem heavy_info (h : TerminalValues A) (hv : v ∈ A.V) (hc : 3 ≤ v.items.card)
    (hi : i ∈ v.items) (hx : 2/3 < inst.val i) :
    v.items.card = 3 ∧ ∀ j ∈ v.items, j ≠ i → inst.val j < 1/3 := by
  constructor
  · by_contra hn
    have h4 : (4 : ℝ) ≤ v.items.card := by exact_mod_cast (show 4 ≤ v.items.card by omega)
    linarith only [((h.vertex v hv).2.2 i hi).2 hc,h4,hx]
  intro j hj hn
  have hm := v.small (show {j,i} ⊂ v.items from
    ⟨insert_subset hj (singleton_subset_iff.mpr hi),fun h' => by
      have hk := card_le_card h'
      rw [card_pair hn] at hk
      omega⟩)
  rw [mass_pair _ hn] at hm
  linarith only [hm,hx]

theorem gamma_floor (h : TerminalValues A) (hd : d ∈ X.big) (hi : i ∈ d.items) :
    floorCoeff (dynCap A i) ≤ gamma d i := by
  obtain ⟨v,hv,rfl,hc⟩ := big_col hd
  change i ∈ v.items at hi
  rw [cap_large hv hc hi,gamma]
  split
  · rename_i hh
    split
    · exact (floor_bounds _).2
    rename_i hn
    obtain ⟨j,hj,hj'⟩ := hh
    have ht := (heavy_info h hv hc hj hj').2 i hi (by rintro rfl; exact hn hj')
    rw [floorCoeff,ite_eq_left ht.le]
  rename_i hn
  have hm : inst.val i ≤ 2/3 := le_of_not_gt (fun he => hn ⟨i,hi,he⟩)
  have hu := ((h.vertex v hv).2.2 i hi).2 hc
  have hs := (h.vertex v hv).2.1
  simp only [items]
  rcases (by omega : v.items.card = 3 ∨ v.items.card = 4 ∨ v.items.card = 5 ∨
    v.items.card = 6) with he|he|he|he <;> norm_num [he] at hu ⊢ <;> unfold floorCoeff <;> split_ifs <;> linarith

private theorem two_large (hc : 4 ≤ v.items.card) :
    (v.items.filter fun i => 1/3 < inst.val i).card ≤ 2 := by
  by_contra! hn
  obtain ⟨S,hs,h3⟩ := exists_subset_card_eq (show 3 ≤
    (v.items.filter fun i => 1/3 < inst.val i).card by omega)
  have hm := v.small (show S ⊂ v.items from
    ⟨hs.trans (filter_subset _ _),fun h' => by have := card_le_card h'; omega⟩)
  have h' := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < S.card by omega))
    (fun i hi => (mem_filter.mp (hs hi)).2)
  rw [sum_const,h3] at h'
  norm_num at h'
  unfold mass at hm
  linarith only [h',hm]

private theorem gamma_budget_small {g : I → ℝ} {a : ℝ} (hc : 4 ≤ v.items.card)
    (ha : 27/40 ≤ a) (hm : ∀ i ∈ v.items, g i ≤ if 1/3 < inst.val i then a else 27/40) :
    mass g v.items ≤ v.items.card * (27/40) + 2 * (a - 27/40) := by
  have he (i) (hi : i ∈ v.items) : g i ≤ 27/40 +
      (if 1/3 < inst.val i then (1 : ℝ) else 0) * (a - 27/40) := by
    apply (hm i hi).trans
    split <;> linarith
  have hh := sum_le_sum he
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,sum_boole] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast two_large hc) (sub_nonneg.mpr ha)))

theorem gamma_budget (h : TerminalValues A) (hd : d ∈ X.big) :
    mass (gamma d) d.items ≤ 26 * (rho d - 6/13) := by
  classical
  obtain ⟨v,hv,rfl,hc⟩ := big_col hd
  by_cases hh : heavy (.inl v)
  · rw [rho,ite_eq_left hh,items]
    obtain ⟨i,hi,hi'⟩ := (show ∃ i ∈ v.items, 2/3 < inst.val i from hh)
    obtain ⟨h3,hx⟩ := heavy_info h hv hc hi hi'
    have hb (j) (hj : j ∈ v.items.erase i) : gamma (.inl v) j ≤ 27/40 := by
      have ht := hx j (mem_erase.mp hj).2 (mem_erase.mp hj).1
      rw [gamma,ite_eq_left hh,ite_eq_right (by linarith only [ht])]
    have hm := mass_const hb
    rw [card_erase_of_mem hi,h3] at hm
    norm_num at hm
    have he := mass_erase (gamma (.inl v)) hi
    rw [show gamma (.inl v) i = 9/4 by rw [gamma,ite_eq_left hh,ite_eq_left hi']] at he
    linarith only [hm,he]
  rw [rho,ite_eq_right hh,items]
  have hs := (h.vertex v hv).2.1
  rcases (by omega : v.items.card = 3 ∨ v.items.card = 4 ∨ v.items.card = 5 ∨
    v.items.card = 6) with h3|h4|h5|h6
  · norm_num [mass,gamma,hh,items,h3]
  · have hu := gamma_budget_small (g := gamma (.inl v)) h4.ge
      (by norm_num : (27:ℝ)/40 ≤ 16/9) (by
        intro i _
        simp only [gamma,ite_eq_right hh,items,h4]
        split_ifs <;> linarith)
    rw [h4] at hu
    norm_num at hu ⊢
    exact hu.trans (by norm_num)
  · have hu := gamma_budget_small (g := gamma (.inl v)) (v := v) (by omega)
      (by norm_num : (27:ℝ)/40 ≤ 3/2) (by
        intro i _
        simp only [gamma,ite_eq_right hh,items,h5]
        split_ifs <;> linarith)
    rw [h5] at hu
    norm_num at hu ⊢
    exact hu.trans (by norm_num)
  norm_num [mass,gamma,hh,items,h6]

/-! The Gram kernel uses the actual surviving labelled vertices. -/

abbrev Vertex (A : State inst) := ↥(↑A.V : Set (Bundle inst 1))

def feature (v : Vertex A) (i : I) : ℝ := if i ∈ v.val.items then 1 else 0
def factor (d : Column inst) : ℝ :=
  if d.price = 1 ∧ d.items.card ≠ 2 then rho d else 1/2
def coeff (d : Column inst) : ℝ := if d.price = 1 then factor d else 3/4

theorem factor_big (hd : d ∈ X.big) : factor d = rho d :=
  ite_eq_left ⟨(mem_filter.mp hd).2,other_card (big_mem hd)⟩

theorem factor_bounds (d : Column inst) : 0 ≤ factor d ∧ factor d ≤ 2/3 := by
  unfold factor rho
  split_ifs <;> norm_num

theorem feature_nn (v : Vertex A) (i : I) : 0 ≤ feature v i := by
  unfold feature
  split <;> norm_num

private theorem tri_feature (tu : Pair u a b) (tv : Pair v a c) (tw : Pair w b c)
    (i : I) :
    ((if i ∈ u.items then (1:ℝ) else 0) + (if i ∈ v.items then 1 else 0) +
      (if i ∈ w.items then 1 else 0)) / 4 =
        (if i ∈ ({a,b,c} : Finset I) then 1 else 0) * (1/2) := by
  simp only [tu.mem,tv.mem,tw.mem,mem_insert,mem_singleton]
  by_cases ha : i = a
  · simp [ha,tu.ne,tv.ne]; norm_num
  by_cases hb : i = b
  · norm_num [ha,hb,tu.ne.symm,tw.ne]
  by_cases hc : i = c
  · norm_num [ha,hb,hc,tv.ne.symm,tw.ne.symm]
  norm_num [ha,hb,hc]

theorem column_profile (hd : d ∈ X.support) :
    ∃ m : Vertex A → ℝ, NN m ∧ (∑ u, m u) = coeff d ∧
      ∀ i, ∑ u, feature u i * m u = inc i d * factor d := by
  classical
  have h := X.valid hd
  cases d with
  | inl v =>
    let w : Vertex A := ⟨v,h.1⟩
    refine ⟨fun u => if u = w then factor (.inl v) else 0,fun u => ?_,?_,fun i => ?_⟩
    · dsimp only
      split
      · exact (factor_bounds _).1
      exact le_rfl
    · simp [coeff,price]
    by_cases hi : i ∈ v.items <;> simp [mul_ite,feature,w,inc,items,hi]
  | inr t =>
    obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp h.2
    have tf : Family A t.1 {a,b,c} := he ▸ h.1
    obtain ⟨u,hu,_,tu⟩ := tf a (by simp) b (by simp) hab
    obtain ⟨v,hv,_,tv⟩ := tf a (by simp) c (by simp) hac
    obtain ⟨w,hw,_,tw⟩ := tf b (by simp) c (by simp) hbc
    let m (x : Vertex A) : ℝ := (if x = ⟨u,hu⟩ then 1/4 else 0) +
      (if x = ⟨v,hv⟩ then 1/4 else 0) + (if x = ⟨w,hw⟩ then 1/4 else 0)
    refine ⟨m,fun x => ?_,?_,fun i => ?_⟩
    · unfold m
      split_ifs <;> norm_num
    · norm_num [m,sum_add_distrib,coeff,price]
    simp only [m,mul_add,sum_add_distrib,mul_ite,mul_zero]
    rw [Fintype.sum_ite_eq',Fintype.sum_ite_eq',Fintype.sum_ite_eq']
    have hf : factor (.inr t : Column inst) = 1/2 := by norm_num [factor,price]
    rw [hf,inc,items,he]
    unfold feature
    linarith only [tri_feature tu tv tw i]

def mu (X : Packing A) (i : I) := ∑ d ∈ X.support, inc i d * factor d * X.wt d
def totalMass (X : Packing A) := ∑ d ∈ X.support, coeff d * X.wt d

theorem gram_masses (X : Packing A) :
    ∃ m : Vertex A → ℝ, NN m ∧ (∑ u, m u) = totalMass X ∧
      ∀ i, ∑ u, feature u i * m u = mu X i := by
  classical
  have h (d : Column inst) : ∃ m : Vertex A → ℝ, d ∈ X.support →
      NN m ∧ (∑ u, m u) = coeff d ∧
        ∀ i, ∑ u, feature u i * m u = inc i d * factor d := by
    by_cases hd : d ∈ X.support
    · obtain ⟨m,hm⟩ := column_profile hd
      exact ⟨m,fun _ => hm⟩
    exact ⟨0,fun he => (hd he).elim⟩
  choose f hf using h
  refine ⟨fun u => ∑ d ∈ X.support, f d u * X.wt d,fun u => ?_,?_,fun i => ?_⟩
  · exact sum_nonneg fun d hd => mul_nonneg ((hf d hd).1 u) (X.nn d)
  · rw [sum_comm]
    exact sum_congr rfl fun d hd => by rw [← sum_mul,(hf d hd).2.1]
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun d hd => by rw [← sum_mul,(hf d hd).2.2]

theorem mu_bound (X : Packing A) (i : I) (r : ℝ) (hr : 0 ≤ r)
    (hf : ∀ d ∈ X.support, i ∈ d.items → factor d ≤ r) : mu X i ≤ r * dynCap A i := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (X.feasible i) hr)
  rw [load,← X.sum_support,mul_sum]
  apply sum_le_sum
  intro d hd
  by_cases hi : i ∈ d.items
  · simp only [inc,ite_eq_left hi,one_mul]
    exact mul_le_mul_of_nonneg_right (hf d hd hi) (X.nn d)
  simp [inc,hi]

theorem mu_large (X : Packing A) (i : I) : mu X i ≤ 2/3 * dynCap A i :=
  mu_bound X i _ (by norm_num) fun d _ _ => (factor_bounds d).2

theorem mu_half (h : TerminalValues A) (X : Packing A) (i : I) : mu X i ≤ 1/2 := by
  by_cases hi : dynCap A i = 1
  · have hf (d) (hd : d ∈ X.support) (he : i ∈ d.items) : factor d ≤ 1/2 := by
      unfold factor
      split
      · rename_i hp
        have hb : d ∈ X.big := mem_filter.mpr ⟨mem_filter.mpr ⟨hd,hp.2⟩,hp.1⟩
        obtain ⟨v,hv,rfl,hc⟩ := big_col hb
        exact ((v.item_lt (by omega) he).ne ((cap_large hv hc he).symm.trans hi)).elim
      exact le_rfl
    simpa [hi] using mu_bound X i _ (by norm_num : (0:ℝ) ≤ 1/2) hf
  obtain ⟨hx,v,hv,hc,hv'⟩ := terminal_cap h hi
  by_cases he : 2/3 < inst.val i
  · have hf (d : Column inst) (_ : d ∈ X.support) (hd : i ∈ d.items) : factor d ≤ 3/5 := by
      have hh : heavy d := ⟨i,hd,he⟩
      unfold factor
      split
      · rw [rho,ite_eq_left hh]
      norm_num
    linarith only [mu_bound X i _ (by norm_num : (0:ℝ) ≤ 3/5) hf,hx]
  linarith only [mu_large X i,cap_large hv hc hv',he]

theorem gram_feasible (h : TerminalValues A) (X : Packing A) :
    ∃ m : Vertex A → ℝ, NN m ∧ (∑ v, m v) = totalMass X ∧
      ∀ u, ∑ v, gram feature u v * m v ≤ 1 := by
  obtain ⟨m,hn,hm,hi⟩ := gram_masses X
  refine ⟨m,hn,hm,fun u => ?_⟩
  have he : ∑ v, gram feature u v * m v = mass (mu X) u.val.items := by
    simp only [gram,sum_mul,mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum,hi]
    simp [feature,mass]
  rw [he]
  have hv : u.val ∈ A.V := u.property
  by_cases hc : 3 ≤ u.val.items.card
  · have hs := mass_scale (A := u.val.items) (fun i _ => mu_large X i)
    linarith only [hs,cap_lt hv hc]
  have hs := mass_const (A := u.val.items) (fun i _ => mu_half h X i)
  have h2 : (u.val.items.card : ℝ) ≤ 2 := by exact_mod_cast (show u.val.items.card ≤ 2 by omega)
  linarith only [hs,h2]

theorem gram_bound (h : TerminalValues A) (X : Packing A) : totalMass X ≤ A.rank := by
  classical
  obtain ⟨m,hn,hm,hf⟩ := gram_feasible h X
  rw [← hm]
  apply abm_spectral_bound A.graph feature m _ _ hn hf A.finite
  · exact fun u v => sum_nonneg fun i _ => mul_nonneg (feature_nn u i) (feature_nn v i)
  intro u v e
  have he : A.Adj u.val v.val := ⟨u.property,v.property,e⟩
  obtain ⟨i,hi,hi'⟩ := he.meet
  have hh := single_le_sum (s := univ)
    (fun j _ => mul_nonneg (feature_nn u j) (feature_nn v j)) (mem_univ i)
  rw [feature,feature,ite_eq_left hi,ite_eq_left hi',one_mul] at hh
  exact hh

theorem gram_surplus (X : Packing A) :
    26 * (totalMass X - 6/13 * X.val) =
      mass X.wt X.edges + (∑ d ∈ X.big, 26 * (rho d - 6/13) * X.wt d) -
        9/2 * mass X.wt X.tris := by
  have hp (d) (hd : d ∈ X.edges) : coeff d * X.wt d = 1/2 * X.wt d := by
    have hc := edge_card hd
    obtain ⟨v,_,rfl,_⟩ := pair_col hd
    simp [coeff,price,factor,hc]
  have hz (d) (hd : d ∈ X.big) : coeff d * X.wt d = rho d * X.wt d := by
    rw [coeff,ite_eq_left (mem_filter.mp hd).2,factor_big hd]
  have ht (d) (hd : d ∈ X.tris) : coeff d * X.wt d = 3/4 * X.wt d := by
    rw [coeff,ite_eq_right (mem_filter.mp hd).2]
  have hs : (∑ d ∈ X.big, 26 * (rho d - 6/13) * X.wt d) =
      26 * ((∑ d ∈ X.big, rho d * X.wt d) - 6/13 * mass X.wt X.big) := by
    unfold mass
    rw [mul_sum,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [totalMass,X.sum_split,sum_congr rfl hp,sum_congr rfl hz,sum_congr rfl ht,
    ← mul_sum,← mul_sum,hs,X.val_split]
  unfold mass
  ring

section Sums
variable {J : Type*} {s : Finset J} {a b : ℝ} {g : J → ℝ} {m : ℕ}

theorem mass_lower (h : ∀ d ∈ s, a ≤ g d) : s.card * a ≤ mass g s := by
  simpa [mass] using sum_le_sum h

theorem mass_count (hc : m ≤ s.card) (ha : 0 ≤ a) (h : ∀ d ∈ s, a ≤ g d) :
    m * a ≤ mass g s :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) ha).trans (mass_lower h)

theorem mass_upper (hc : s.card ≤ m) (ha : 0 ≤ a) (h : ∀ d ∈ s, g d ≤ a) :
    mass g s ≤ m * a :=
  (mass_const h).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) ha)

theorem mass_strict (hs : s.Nonempty) (h : ∀ d ∈ s, g d < a) : mass g s < s.card * a := by
  simpa [mass] using sum_lt_sum_of_nonempty hs h

theorem mass_one {d : J} (hd : d ∈ s) (hc : s.card = 1) : mass g s = g d := by
  obtain ⟨e,rfl⟩ := card_eq_one.mp hc
  rw [mem_singleton.mp hd,mass_single]

variable [DecidableEq J]

theorem mass_two {d : J} (hd : d ∈ s) (hc : s.card = 2) :
    ∃ e ∈ s, d ≠ e ∧ mass g s = g d + g e := by
  obtain ⟨e,he⟩ := card_eq_one.mp (show (s.erase d).card = 1 by rw [card_erase_of_mem hd,hc])
  have he' : e ∈ s.erase d := by simp [he]
  refine ⟨e,(mem_erase.mp he').2,(mem_erase.mp he').1.symm,?_⟩
  rw [← mass_erase g hd,he,mass_single,add_comm]

theorem max_pair (hc : 2 ≤ s.card) (g : J → ℝ) :
    ∃ d ∈ s, ∃ e ∈ s, d ≠ e ∧ 2 * mass g s ≤ s.card * (g d + g e) := by
  obtain ⟨d,hd,hm⟩ := exists_max_image s g (card_pos.mp (by omega))
  have hr := card_erase_of_mem hd
  obtain ⟨e,he,hn⟩ := exists_max_image (s.erase d) g (card_pos.mp (by omega))
  obtain ⟨hne,he'⟩ := mem_erase.mp he
  refine ⟨d,hd,e,he',hne.symm,?_⟩
  have hh := mass_const hn
  rw [hr,Nat.cast_sub (by omega),Nat.cast_one] at hh
  have h2 : (2:ℝ) ≤ s.card := by exact_mod_cast hc
  linarith only [hh,mass_erase g hd,mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr (hm e he'))]

theorem mass_pairwise (hc : 2 ≤ s.card)
    (h : ∀ d ∈ s, ∀ e ∈ s, d ≠ e → g d + g e < a) :
    2 * mass g s < s.card * a := by
  obtain ⟨d,hd,e,he,hn,hb⟩ := max_pair hc g
  exact hb.trans_lt (mul_lt_mul_of_pos_left (h d hd e he hn)
    (Nat.cast_pos.mpr (by omega)))

end Sums

namespace Packing
variable (X : Packing A)

def largerPay (i : I) := ∑ d ∈ X.L i, gamma d i * X.wt d
def transfer (i : I) := 3/2 * (X.T i).card - 3/2 * X.Rload i
def base (i : I) := X.largerPay i + X.transfer i
def potential (i : I) := X.Pload i / 2 + X.base i

theorem transfer_sum (i : I) : X.transfer i = ∑ d ∈ X.T i, (3/2 - 3/2 * X.wt d) := by
  rw [transfer,Rload,mass,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,mul_comm]

theorem potential_sum (h : TerminalValues A) :
    (∑ i, X.potential i) - 9/2 * X.tris.card ≤ 26 * (totalMass X - 6/13 * X.val) := by
  have hp : (∑ i, X.Pload i / 2) = mass X.wt X.edges := by
    unfold Pload E mass
    simp only [div_eq_mul_inv,← sum_mul]
    rw [touch_sum]
    simp only [sum_const,nsmul_eq_mul]
    rw [sum_mul]
    exact sum_congr rfl fun d hd => by rw [edge_card hd]; push_cast; ring
  have ht : (∑ i, X.transfer i) = 9/2 * X.tris.card - 9/2 * mass X.wt X.tris := by
    simp_rw [transfer_sum]
    unfold T
    rw [touch_sum]
    have he (d) (hd : d ∈ X.tris) :
        (∑ _i ∈ d.items, (3/2 - 3/2 * X.wt d)) = 9/2 - 9/2 * X.wt d := by
      obtain ⟨q,K,rfl,t⟩ := tri_col hd
      rw [sum_const,items,t.2,nsmul_eq_mul]
      push_cast
      ring
    rw [sum_congr rfl he,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,mul_comm]
    rfl
  have hl : ∑ i, X.largerPay i ≤ ∑ d ∈ X.big, 26 * (rho d - 6/13) * X.wt d := by
    unfold largerPay L
    rw [touch_sum]
    apply sum_le_sum
    intro d hd
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (gamma_budget h hd) (X.nn d)
  simp only [potential,base,sum_add_distrib,hp,ht,gram_surplus]
  linarith only [hl]

variable {X}
theorem single_edge (hd : d ∈ X.E i) : X.wt d ≤ X.Pload i :=
  single_le_sum (fun j _ => X.nn j) hd
theorem edge_pos (hd : d ∈ X.E i) : 0 < X.wt d := X.pos (edge_mem (E_mem hd))
theorem tri_pos (hd : d ∈ X.T i) : 0 < X.wt d := X.pos (other_mem (tri_mem (T_mem hd)))
theorem big_pos (hd : d ∈ X.L i) : 0 < X.wt d := X.pos (other_mem (big_mem (L_mem hd)))

theorem unit_empty (hi : dynCap A i = 1) : X.L i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨v,hv,_,hc,hx⟩ := L_col hd
  exact (v.item_lt (by omega) hx).ne ((cap_large hv hc hx).symm.trans hi)

theorem unit_load (hi : dynCap A i = 1) (ht : X.Tight i) :
    X.Pload i + X.Rload i = 1 := by
  simpa [Zload,unit_empty hi,hi] using X.tight_eq ht

theorem unit_base (X : Packing A) (hi : dynCap A i = 1) :
    X.base i = 3/2 * (X.T i).card - 3/2 * X.Rload i := by
  simp [base,largerPay,unit_empty hi,transfer]

theorem load_le (X : Packing A) (i : I) : X.Pload i + X.Zload i + X.Rload i ≤ dynCap A i :=
  (X.loads i).symm.trans_le (X.feasible i)

theorem p_nn (X : Packing A) (i : I) : 0 ≤ X.Pload i := X.nn.nonneg _
theorem z_nn (X : Packing A) (i : I) : 0 ≤ X.Zload i := X.nn.nonneg _
theorem r_nn (X : Packing A) (i : I) : 0 ≤ X.Rload i := X.nn.nonneg _
theorem r_le (X : Packing A) (i : I) : X.Rload i ≤ dynCap A i := by
  linarith only [X.load_le i,X.p_nn i,X.z_nn i]

theorem larger_ge (h : TerminalValues A) (X : Packing A) (i : I) :
    floorCoeff (dynCap A i) * X.Zload i ≤ X.largerPay i := by
  rw [Zload,mass,mul_sum]
  exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_right
    (gamma_floor h (L_mem hd) (mem_filter.mp hd).2) (X.nn d)

end Packing

def other (d : Column inst) (i : I) :=
  if h : (d.items.erase i).Nonempty then Classical.choose h else i

theorem other_eq (tv : Pair v i j) : other (.inl v) i = j := by
  have h : j ∈ v.items.erase i := mem_erase.mpr ⟨tv.ne.symm,tv.right⟩
  have hh : ((items (.inl v : Column inst)).erase i).Nonempty := ⟨j,h⟩
  rw [other,dite_eq_left hh]
  obtain ⟨hn,hm⟩ := mem_erase.mp (Classical.choose_spec hh)
  exact (tv.mem.mp hm).resolve_left hn

theorem edge_other (hd : d ∈ X.E i) :
    d ∈ X.E (other d i) ∧ other d (other d i) = i ∧ i ≠ other d i ∧
      d.items = {i,other d i} := by
  obtain ⟨v,_,j,rfl,t⟩ := E_col hd
  rw [other_eq t,other_eq t.symm]
  exact ⟨mem_filter.mpr ⟨E_mem hd,t.right⟩,rfl,t.ne,t.eq⟩

structure Accounting (Z : StoppedState inst Q (f p inst)) (X : Packing A)
    : Prop extends NoPay Z X where
  extreme : X.Extreme

namespace Accounting
variable (H : Accounting Z X)
include H

theorem values : TerminalValues A := terminal_values Z H.sub

theorem edge (hd : d ∈ X.E i) :
    X.wt d < dynCap A i + dynCap A (other d i) - 7/6 := by
  obtain ⟨v,hv,j,rfl,t⟩ := E_col hd
  rw [other_eq t]
  exact H.pair hv t

theorem two (hd : d ∈ X.E i) (he : e ∈ X.E i) (hne : d ≠ e) :
    X.wt d + X.wt e < dynCap A i - 1/6 ∧
    (1/3 ≤ X.wt d + X.wt e ∨ dynCap A (other d i) = 1 ∨ dynCap A (other e i) = 1 →
      X.wt d + X.wt e < dynCap A i + dynCap A (other d i) + dynCap A (other e i) - 13/6) := by
  obtain ⟨v,hv,j,rfl,t⟩ := E_col hd
  obtain ⟨w,hw,k,rfl,s⟩ := E_col he
  rw [other_eq t,other_eq s]
  apply H.pairs hv t hw s
  rintro rfl
  exact hne (X.distinct H.extreme (edge_mem (E_mem hd)) (edge_mem (E_mem he))
    (t.eq.trans s.eq.symm))

theorem tp (hd : d ∈ X.T i) (he : e ∈ X.E i) :
    X.wt d + X.wt e < dynCap A i + dynCap A (other e i) - 4/3 := by
  obtain ⟨q,K,rfl,t,hi⟩ := T_col hd
  obtain ⟨v,hv,j,rfl,s⟩ := E_col he
  rw [other_eq s]
  exact H.tri_pair t hi hv s

theorem tt (hd : d ∈ X.T i) (he : e ∈ X.T i) (hne : d ≠ e) :
    X.wt d + X.wt e < 2/3 ∧ X.wt d + X.wt e < dynCap A i - 1/3 := by
  obtain ⟨q,K,rfl,t,hi⟩ := T_col hd
  obtain ⟨r,S,rfl,s,hj⟩ := T_col he
  exact H.triangles t s hi hj (fun h => hne (congrArg _ h))

theorem tri_small (hd : d ∈ X.T i) : X.wt d < 2/3 := by
  obtain ⟨q,K,rfl,t,_⟩ := T_col hd
  exact H.tri_lt t

theorem tri_load (hk : 2 ≤ (X.T i).card) :
    2 * X.Rload i < (X.T i).card * (2/3) ∧
    2 * X.Rload i < (X.T i).card * (dynCap A i - 1/3) :=
  ⟨mass_pairwise hk (fun _ hd _ he hn => (H.tt hd he hn).1),
    mass_pairwise hk (fun _ hd _ he hn => (H.tt hd he hn).2)⟩

theorem exception (hd : d ∈ X.T i) (he : e ∈ X.L i) :
    X.wt d + 2 * X.wt e < dynCap A i - 1/3 ∧
    X.wt d + 2 * X.wt e < 2/3 - dynCap A i ∧ X.wt e < 1/12 := by
  obtain ⟨q,K,rfl,t,hi⟩ := T_col hd
  obtain ⟨v,hv,rfl,hc,hj⟩ := L_col he
  obtain ⟨h₁,h₂,h₃⟩ := H.exceptional t hi hv hc hj
  obtain ⟨ha,hb⟩ := le_min_iff.mp h₂
  exact ⟨h₁.trans_le ha,h₁.trans_le hb,by linarith only [h₁,h₂,h₃,tri_pos hd]⟩

theorem tiny (hi : dynCap A i ≠ 1) (hd : d ∈ X.T i) :
    1/3 < dynCap A i ∧ dynCap A i < 2/3 ∧ X.wt d < 1/6 ∧ X.wt d < dynCap A i - 1/3 := by
  obtain ⟨q,K,rfl,t,hj⟩ := T_col hd
  obtain ⟨_,v,hv,hc,hx⟩ := terminal_cap H.values hi
  obtain ⟨h₁,h₂,h₃⟩ := H.exceptional t hj hv hc hx
  have he := h₁.trans_le h₂
  rw [lt_min_iff] at he
  obtain ⟨ha,hb⟩ := he
  constructor
  · linarith only [ha,X.nn (.inl v),tri_pos hd]
  exact ⟨by linarith only [hb,X.nn (.inl v),tri_pos hd],
    by linarith only [ha,hb,X.nn (.inl v)],by linarith only [ha,X.nn (.inl v)]⟩

theorem base_nn (i : I) : 0 ≤ X.base i := by
  have h := (floor_bounds (dynCap A i)).1
  apply add_nonneg ((mul_nonneg (by linarith only [h]) (X.z_nn i)).trans (larger_ge H.values X i))
  rw [transfer_sum]
  exact sum_nonneg fun d hd => by linarith only [H.tri_small hd]

theorem base_nonunit (hi : dynCap A i ≠ 1) :
    floorCoeff (dynCap A i) * (X.Zload i + X.Rload i) ≤ X.base i := by
  rw [mul_add,base,transfer_sum,Rload,mass,mul_sum]
  apply add_le_add (larger_ge H.values X i)
  apply sum_le_sum
  intro d hd
  have ht := (H.tiny hi hd).2.2.1
  linarith only [ht,mul_le_mul_of_nonneg_right (floor_bounds (dynCap A i)).2 (X.nn d)]

end Accounting

/-! Branch estimates as local inequalities. A child promises a lower bound
on its descendant sum minus the incoming half-edge. The branch lemma checks
that the promises are met simultaneously, by summing over a subtree. -/

namespace Packing
variable (X : Packing A)

def promise (i : I) (d : Column inst) : ℝ :=
  let c := dynCap A i
  let p := X.wt d
  if c = 1 then
    if 1/3 ≤ p then 2 - p else 3/2 - p
  else if c ≤ 1/3 then 27/40 * (c-p)
  else if (X.E i).card ≤ 1 then floorCoeff c * (c-p)
  else if dynCap A (other d i) = 1 then
    if 2/3 < c then 3/2 else 7/6
  else c-p+1/3

def child (i : I) (d : Column inst) := X.promise (other d i) d

def fund (i : I) := X.Pload i + X.base i + mass (X.child i) (X.E i)

theorem unit_child (hi : dynCap A (other d i) = 1) :
    3/2 - X.wt d ≤ X.child i d ∧ (1/3 ≤ X.wt d → X.child i d = 2 - X.wt d) := by
  simp only [child,promise,ite_eq_left hi]
  split <;> constructor <;> intros <;> linarith

end Packing

namespace Accounting
variable (H : Accounting Z X)
include H

theorem gap (hd : d ∈ X.E i) :
    X.wt d < 5/6 ∧ 1/6 < dynCap A (other d i) - X.wt d := by
  constructor <;> linarith only [H.edge hd,cap_le A i,cap_le A (other d i)]

theorem child_nonunit (hd : d ∈ X.E i) (hu : dynCap A (other d i) ≠ 1)
    (hc : 1/3 < dynCap A (other d i)) :
    floorCoeff (dynCap A (other d i)) * (dynCap A (other d i) - X.wt d) = X.child i d ∨
    (dynCap A (other d i) - X.wt d + 1/3 ≤ X.child i d ∧
      (dynCap A i = 1 → 7/6 ≤ X.child i d ∧
        (2/3 < dynCap A (other d i) → 3/2 ≤ X.child i d))) := by
  have h5 := (terminal_cap H.values hu).1
  have hp := X.nn d
  simp only [child,promise,ite_eq_right hu,ite_eq_right hc.not_ge,(edge_other hd).2.1]
  split
  · exact .inl rfl
  right
  split_ifs <;> refine ⟨by linarith,?_⟩ <;> intros <;> first | contradiction | constructor <;> intros <;> linarith

theorem child_mid (hd : d ∈ X.E i) (hc : 1/3 < dynCap A (other d i)) :
    dynCap A (other d i) - X.wt d ≤ X.child i d := by
  by_cases hu : dynCap A (other d i) = 1
  · linarith only [hu,(X.unit_child hu).1]
  rcases H.child_nonunit hd hu hc with h|h
  · rw [← h]
    have hm := (H.gap hd).2
    exact le_mul_of_one_le_left (by linarith only [hm]) (by linarith only [floor_mid hc])
  linarith only [h.1]

theorem child_min (hd : d ∈ X.E i) : 9/80 ≤ X.child i d := by
  have hg := (H.gap hd).2
  by_cases hc : 1/3 < dynCap A (other d i)
  · linarith only [hg,H.child_mid hd hc]
  have hu : dynCap A (other d i) ≠ 1 := by linarith only [hc]
  simp only [child,promise,ite_eq_right hu,ite_eq_left (not_lt.mp hc)]
  linarith only [hg]

theorem child_unit (hd : d ∈ X.E i) (hu : dynCap A (other d i) = 1) :
    1 ≤ X.child i d := by
  obtain ⟨hl,hh⟩ := X.unit_child (d := d) hu
  by_cases hp : 1/3 ≤ X.wt d
  · linarith only [hh hp,(H.gap hd).1]
  linarith only [hp,hl]

theorem children_nn {D' : Finset (Column inst)} (hs : D' ⊆ X.E i) : 0 ≤ mass (X.child i) D' :=
  sum_nonneg fun d hd => by linarith only [H.child_min (hs hd)]

theorem child_two (hu : dynCap A i = 1) (hd : d ∈ X.E i) (he : e ∈ X.E i)
    (hn : d ≠ e) (hp : 1/3 ≤ X.wt d + X.wt e) : X.wt e + 1/6 ≤ X.child i d := by
  have hb := (H.two hd he hn).2 (.inl hp)
  have hm : 1/3 < dynCap A (other d i) := by
    linarith only [hp,hu,hb,cap_le A (other e i)]
  linarith only [hu,hb,cap_le A (other e i),H.child_mid hd hm]

private theorem unit_no_tri_small (hu : dynCap A i = 1) (hd : d ∈ X.E i)
    (hl : X.Pload i = 1) (hs : (X.E i).card ≤ 4) :
    ∀ e ∈ (X.E i).erase d, 1/6 ≤ X.child i e := by
  intro e he
  obtain ⟨hne,he⟩ := mem_erase.mp he
  have hm : ((X.E i).erase e).Nonempty := ⟨d,mem_erase.mpr ⟨hne.symm,hd⟩⟩
  obtain ⟨a,ha,hmax⟩ := exists_max_image _ X.wt hm
  have hh := mass_upper (m := 3) (by rw [card_erase_of_mem he]; omega)
    (X.nn a) hmax
  rw [Nat.cast_ofNat] at hh
  have hsum := mass_erase X.wt he
  change _ + _ = X.Pload i at hsum
  have hp : 1/3 ≤ X.wt e + X.wt a := by
    linarith only [hl,hsum,hh,X.nn e]
  obtain ⟨hn,ha⟩ := mem_erase.mp ha
  linarith only [H.child_two hu he ha hn.symm hp,X.nn a]

private theorem unit_no_tri (hu : dynCap A i = 1) (hd : d ∈ X.E i)
    (hl : X.Pload i = 1) :
    1/2 ≤ mass (X.child i) ((X.E i).erase d) ∧
    (1/3 ≤ X.wt d → 1 ≤ mass (X.child i) ((X.E i).erase d)) := by
  let s := (X.E i).erase d
  have hs : s.card = (X.E i).card - 1 := card_erase_of_mem hd
  have ha := mass_erase X.wt hd
  change mass X.wt s + X.wt d = X.Pload i at ha
  have hq : 2 ≤ s.card := by
    by_contra! h
    rcases s.eq_empty_or_nonempty with he|⟨e,he⟩
    · rw [he,mass_empty] at ha
      linarith only [ha,hl,(H.gap hd).1]
    have hc := card_pos.mpr (show s.Nonempty from ⟨e,he⟩)
    rw [mass_one he (by omega)] at ha
    obtain ⟨hn,he⟩ := mem_erase.mp he
    linarith only [ha,hl,hu,(H.two he hd hn).1]
  have hh (hp : 1/6 ≤ X.wt d) (hp' : ∀ e ∈ s, 1/3 ≤ X.wt e + X.wt d) :
      2 * (X.wt d + 1/6) ≤ mass (X.child i) s := by
    have h := mass_count hq (by linarith only [hp] : 0 ≤ X.wt d + 1/6)
      (g := X.child i) (fun e he => H.child_two hu (mem_erase.mp he).2 hd
        (mem_erase.mp he).1 (hp' e he))
    simpa using h
  refine ⟨?_,fun hp => ?_⟩
  · change 1/2 ≤ mass (X.child i) s
    rcases (by omega : s.card = 2 ∨ s.card = 3 ∨ s.card = 4 ∨ 5 ≤ s.card) with he|he|he|he
    · have hgt (e) (he' : e ∈ s) : 1/6 < X.wt d ∧ 1/6 < X.wt e := by
        obtain ⟨a,ha',hn,hf⟩ := mass_two (g := X.wt) he' he
        obtain ⟨hnd,he'⟩ := mem_erase.mp he'
        obtain ⟨han,ha'⟩ := mem_erase.mp ha'
        constructor <;> linarith only [ha,hf,hl,hu,(H.two he' ha' hn).1,(H.two ha' hd han).1]
      obtain ⟨a,ha'⟩ := card_pos.mp (show 0 < s.card by omega)
      have hb := hh (hgt a ha').1.le (fun e h => by
        linarith only [(hgt e h).1,(hgt e h).2])
      linarith only [hb,(hgt a ha').1]
    · have hb := mass_lower (g := X.child i) (s := s)
        (H.unit_no_tri_small hu hd hl (by omega))
      rw [he,Nat.cast_ofNat] at hb
      linarith only [hb]
    · have hc : (X.E i).card = 5 := by omega
      obtain ⟨a,ha',b,hb,hn,hm⟩ := max_pair (show 2 ≤ (X.E i).card by omega) X.wt
      rw [hc,Nat.cast_ofNat,show mass X.wt (X.E i) = 1 from hl] at hm
      have hex : ∃ e ∈ s, 1/6 ≤ X.child i e := by
        by_cases had : a = d
        · refine ⟨b,mem_erase.mpr ⟨had ▸ hn.symm,hb⟩,?_⟩
          linarith only [H.child_two hu hb ha' hn.symm (by linarith only [hm]),X.nn a]
        refine ⟨a,mem_erase.mpr ⟨had,ha'⟩,?_⟩
        linarith only [H.child_two hu ha' hb hn (by linarith only [hm]),X.nn b]
      obtain ⟨e,he',hl'⟩ := hex
      have hb' := mass_lower (s := s.erase e) (g := X.child i)
        (fun a ha => H.child_min (mem_erase.mp (mem_erase.mp ha).2).2)
      rw [card_erase_of_mem he',he] at hb'
      norm_num at hb'
      linarith only [hb',hl',mass_erase (X.child i) he']
    have h5 := mass_count he (by norm_num : (0:ℝ) ≤ 9/80) (g := X.child i)
      (fun e he => H.child_min (mem_erase.mp he).2)
    rw [Nat.cast_ofNat] at h5
    linarith only [h5]
  change 1 ≤ mass (X.child i) s
  have hb := hh (by linarith only [hp]) (fun e _ => by linarith only [hp,X.nn e])
  linarith only [hb,hp]

private theorem unit_branch_tri (hu : dynCap A i = 1) (ht : X.Tight i)
    (hd : d ∈ X.E i) (hk : 1 ≤ (X.T i).card) :
    2 ≤ 1 + 3/2 * (X.T i).card - 5/2 * X.Rload i +
      mass (X.child i) ((X.E i).erase d) := by
  have hn := H.children_nn (erase_subset d (X.E i))
  rcases (by omega : (X.T i).card = 1 ∨ (X.T i).card = 2 ∨ 3 ≤ (X.T i).card) with h|h|h
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (X.T i).card by omega)
    have he : X.Rload i = X.wt a := mass_one ha h
    have hf (b) (hb : b ∈ X.E i) : X.Rload i + X.wt b < 2/3 :=
      by linarith only [H.tp ha hb,he,hu,cap_le A (other b i)]
    have hl (b) (hb : b ∈ (X.E i).erase d) : 1/3 + X.Rload i ≤ X.child i b := by
      have hb' := (mem_erase.mp hb).2
      have hp := H.tp ha hb'
      have hc : 1/3 < dynCap A (other b i) := by
        linarith only [hp,hu,X.nn b,X.nn a]
      linarith only [he,hp,hu,H.child_mid hb' hc]
    have hs := mass_erase X.wt hd
    change _ + _ = X.Pload i at hs
    rw [h,Nat.cast_one]
    rcases ((X.E i).erase d).eq_empty_or_nonempty with he'|⟨e,he'⟩
    · rw [he',mass_empty] at hs
      linarith only [hs,hf _ hd,unit_load hu ht]
    by_cases hc : ((X.E i).erase d).card = 1
    · rw [mass_one he' hc] at hs
      rw [mass_one he' hc]
      linarith only [hs,hf _ hd,hf _ (mem_erase.mp he').2,unit_load hu ht,hl e he']
    have hq := card_pos.mpr (show ((X.E i).erase d).Nonempty from ⟨e,he'⟩)
    have hm := mass_count (show 2 ≤ ((X.E i).erase d).card by omega)
      (by linarith only [X.r_nn i] : 0 ≤ 1/3 + X.Rload i) hl
    rw [Nat.cast_ofNat] at hm
    linarith only [hm,he,H.tri_small ha]
  · have he := (H.tri_load h.ge).1
    rw [h,Nat.cast_ofNat] at he ⊢
    linarith only [he,hn]
  have hh : (3:ℝ) ≤ (X.T i).card := by exact_mod_cast h
  linarith only [hh,hn,X.r_le i,hu]

private theorem unit_branch (hu : dynCap A i = 1) (ht : X.Tight i) (hd : d ∈ X.E i) :
    X.promise i d ≤ X.Pload i - X.wt d + X.base i + mass (X.child i) ((X.E i).erase d) := by
  rw [X.unit_base hu]
  have hl := unit_load hu ht
  simp only [promise,ite_eq_left hu]
  by_cases hk : 1 ≤ (X.T i).card
  · have he := H.unit_branch_tri hu ht hd hk
    split <;> linarith only [he,hl]
  have he : (X.T i).card = 0 := by omega
  have hz : X.Rload i = 0 := by rw [Rload,card_eq_zero.mp he,mass_empty]
  have hh := H.unit_no_tri hu hd (by linarith only [hz,hl])
  rw [he,Nat.cast_zero]
  split
  · rename_i hp
    linarith only [hh.2 hp,hl,hz]
  linarith only [hh.1,hl,hz]

private theorem high_branch (ht : X.Tight i) (hd : d ∈ X.E i)
    (hc : 2/3 < dynCap A i) (hu : dynCap A i ≠ 1)
    (hp : dynCap A (other d i) = 1) (hq : 1 < (X.E i).card) :
    3/2 ≤ X.Pload i - X.wt d + X.base i + mass (X.child i) ((X.E i).erase d) := by
  have h5 := (terminal_cap H.values hu).1
  have hb := H.base_nonunit hu
  rw [floor_top hc] at hb
  have he := X.tight_eq ht
  have hh (e) (he : e ∈ (X.E i).erase d) :
      7/6 - dynCap A i + X.wt d ≤ X.child i e := by
    obtain ⟨hn,he⟩ := mem_erase.mp he
    have h := (H.two hd he hn.symm).2 (.inr (.inl hp))
    have hc' : 1/3 < dynCap A (other e i) := by
      linarith only [h,h5,hp,X.nn d,X.nn e]
    linarith only [h,hp,H.child_mid he hc']
  have hcard := card_erase_of_mem hd
  have h0 := X.z_nn i
  have h1 := X.r_nn i
  by_cases hq' : 2 ≤ ((X.E i).erase d).card
  · have hm := mass_count hq' (by linarith only [h5,X.nn d] :
        0 ≤ 7/6 - dynCap A i + X.wt d) hh
    rw [Nat.cast_ofNat] at hm
    linarith only [hm,h5,hb,he,h0,h1,X.nn d]
  have hq1 : ((X.E i).erase d).card = 1 := by omega
  obtain ⟨e,hj⟩ := card_pos.mp (show 0 < ((X.E i).erase d).card by omega)
  have hw := mass_erase X.wt hd
  change _ + _ = X.Pload i at hw
  rw [mass_one hj hq1] at hw ⊢
  by_cases hy : dynCap A (other e i) = 1
  · linarith only [hw,hb,h0,h1,(X.unit_child (d := e) hy).1]
  have hh' := hh e hj
  obtain ⟨hn,hj⟩ := mem_erase.mp hj
  have hl := (H.two hd hj hn.symm).2 (.inr (.inl hp))
  linarith only [hw,hb,he,hh',hl,hp,(terminal_cap H.values hy).1]

private theorem nonunit_branch (hu : dynCap A i ≠ 1) (ht : X.Tight i) (hd : d ∈ X.E i) :
    X.promise i d ≤ X.Pload i - X.wt d + X.base i + mass (X.child i) ((X.E i).erase d) := by
  have hc := (terminal_cap H.values hu).1
  have he := X.tight_eq ht
  have hb := H.base_nonunit hu
  have hn := H.children_nn (erase_subset d (X.E i))
  simp only [promise,ite_eq_right hu]
  split
  · rename_i hl
    rw [floorCoeff,ite_eq_left hl] at hb
    linarith only [he,hb,hn,single_edge hd]
  rename_i hm
  have hg := le_mul_of_one_le_left
    (add_nonneg (X.z_nn i) (X.r_nn i)) (show 1 ≤ floorCoeff (dynCap A i) by
      linarith only [floor_mid (lt_of_not_ge hm)])
  have hbase : X.Zload i + X.Rload i ≤ X.base i := hg.trans hb
  split
  · rename_i hq
    have hpos := card_pos.mpr (show (X.E i).Nonempty from ⟨d,hd⟩)
    have hh : X.Pload i = X.wt d := mass_one hd (by omega)
    rw [show dynCap A i - X.wt d = X.Zload i + X.Rload i by linarith only [hh,he]]
    linarith only [hb,hn,hh]
  rename_i hq
  obtain ⟨e,he'⟩ := card_pos.mp (show 0 < ((X.E i).erase d).card by
    rw [card_erase_of_mem hd]; omega)
  have hl : X.child i e ≤ mass (X.child i) ((X.E i).erase d) :=
    single_le_sum (fun a ha => by linarith only [H.child_min (mem_erase.mp ha).2]) he'
  obtain ⟨hne,he'⟩ := mem_erase.mp he'
  have hy := H.edge he'
  have hh : 1/3 < dynCap A (other e i) := by linarith only [hy,hc,X.nn e]
  have hj := H.child_mid he' hh
  split
  · rename_i hp
    split
    · rename_i hh'
      exact H.high_branch ht hd hh' hu hp (by omega)
    have h2 := (H.two hd he' hne.symm).2 (.inr (.inl hp))
    linarith only [hbase,he,hj,hl,h2,hp]
  linarith only [hbase,he,hj,hl,hy,hc]

theorem branch (ht : X.Tight i) (hd : d ∈ X.E i) :
    X.promise i d ≤ X.Pload i - X.wt d + X.base i + mass (X.child i) ((X.E i).erase d) := by
  by_cases hu : dynCap A i = 1
  · exact H.unit_branch hu ht hd
  exact H.nonunit_branch hu ht hd

/-! Unit triangle roots. -/

theorem unit_child_tri (hu : dynCap A i = 1) (hd : d ∈ X.T i) (he : e ∈ X.E i)
    {b : ℝ} (hb : b ≤ 7/6) (hb' : b ≤ 1/2 + 3/2 * X.wt d) :
    b ≤ X.child i e := by
  have hh := H.tp hd he
  have hy := H.tri_small hd
  by_cases hv : dynCap A (other e i) = 1
  · linarith only [hb',hh,hy,hu,hv,(X.unit_child (d := e) hv).1]
  have hc : 1/3 < dynCap A (other e i) := by linarith only [hh,hu,X.nn d,X.nn e]
  rcases H.child_nonunit he hv hc with heq|hs
  · have hm := mul_le_mul_of_nonneg_right (floor_mid hc)
      (show 0 ≤ dynCap A (other e i) - X.wt e by linarith only [(H.gap he).2])
    linarith only [hh,hu,hb',heq,hm]
  exact hb.trans (hs.2 hu).1

private theorem unit_three_tri (hu : dynCap A i = 1) (ht : X.Tight i)
    (hk : (X.T i).card = 3) :
    5/2 * X.Rload i - 1 ≤ mass (X.child i) (X.E i) := by
  obtain ⟨d,hd,hmax⟩ := exists_max_image _ X.wt (card_pos.mp (show 0 < (X.T i).card by omega))
  have hm : X.Rload i ≤ 3 * X.wt d := by
    simpa [hk,Rload] using mass_const hmax
  have hr := (H.tri_load (show 2 ≤ (X.T i).card by omega)).1
  rw [hk,Nat.cast_ofNat] at hr
  have hl := unit_load hu ht
  by_cases hq : 2 ≤ (X.E i).card
  · have hb := mass_count hq (by linarith only [X.r_nn i] : 0 ≤ 1/2 + X.Rload i / 2)
      (g := X.child i) fun e he => H.unit_child_tri hu hd he
        (by linarith only [hr]) (by linarith only [hm])
    rw [Nat.cast_ofNat] at hb
    linarith only [hr,hb]
  rcases (X.E i).eq_empty_or_nonempty with he|⟨e,he⟩
  · rw [Pload,he,mass_empty] at hl
    linarith only [hl,hr]
  have hc := card_pos.mpr (show (X.E i).Nonempty from ⟨e,he⟩)
  have hq' : (X.E i).card = 1 := by omega
  rw [mass_one he hq']
  rw [Pload,mass_one he hq'] at hl
  have hh := H.tp hd he
  have hy : 2/3 < dynCap A (other e i) := by linarith only [hh,hu,hl,hm,hr]
  by_cases hv : dynCap A (other e i) = 1
  · linarith only [hl,hr,(X.unit_child (d := e) hv).1]
  rcases H.child_nonunit he hv (by linarith only [hy]) with heq|hs
  · rw [floor_top hy] at heq
    linarith only [heq,hh,hu,hm,hr]
  linarith only [hr,(hs.2 hu).2 hy]

private theorem unit_two_tri (hu : dynCap A i = 1) (ht : X.Tight i)
    (hk : (X.T i).card = 2) :
    1/2 + 5/2 * X.Rload i ≤ mass (X.child i) (X.E i) := by
  obtain ⟨d,hd,hmax⟩ := exists_max_image _ X.wt (card_pos.mp (show 0 < (X.T i).card by omega))
  have hm : X.Rload i ≤ 2 * X.wt d := by simpa [hk,Rload] using mass_const hmax
  have hr := (H.tri_load hk.ge).1
  rw [hk,Nat.cast_ofNat] at hr
  have hl := unit_load hu ht
  have hq : 2 ≤ (X.E i).card := by
    by_contra! hn
    rcases (X.E i).eq_empty_or_nonempty with he|⟨e,he⟩
    · rw [Pload,he,mass_empty] at hl
      linarith only [hl,hr]
    have hc := card_pos.mpr (show (X.E i).Nonempty from ⟨e,he⟩)
    rw [Pload,mass_one he (by omega)] at hl
    linarith only [hm,hl,hr,H.tp hd he,hu,cap_le A (other e i)]
  have lower (e) (he : e ∈ X.E i) : 1/4 + 5/4 * X.Rload i ≤ X.child i e := by
    by_cases hr' : X.Rload i ≤ 1/3
    · exact H.unit_child_tri hu hd he (by linarith only [hr']) (by linarith only [hm,hr'])
    have hh := H.tp hd he
    have hc : 1/2 < dynCap A (other e i) := by linarith only [hr',hu,hh,hm,X.nn e]
    by_cases hv : dynCap A (other e i) = 1
    · linarith only [hr,hm,hh,hu,hv,(X.unit_child (d := e) hv).1]
    rcases H.child_nonunit he hv (by linarith only [hc]) with heq|hs
    · have hb := mul_le_mul_of_nonneg_right (floor_high hc)
        (show 0 ≤ dynCap A (other e i) - X.wt e by linarith only [(H.gap he).2])
      linarith only [heq,hb,hm,hr,hh,hu]
    linarith only [hr,(hs.2 hu).1]
  have hb := mass_count hq (by linarith only [X.r_nn i] : 0 ≤ 1/4 + 5/4 * X.Rload i) lower
  rw [Nat.cast_ofNat] at hb
  linarith only [hb]

private theorem unit_two_edges (hu : dynCap A i = 1) (hd : d ∈ X.T i)
    (hl : X.Pload i + X.wt d = 1) (hq : (X.E i).card = 2) :
    2 + 5/2 * X.wt d ≤ mass (X.child i) (X.E i) := by
  have hy2 := mass_strict (card_pos.mp (show 0 < (X.E i).card by omega))
    (g := X.wt) (a := 2/3 - X.wt d) (fun e he => by
      linarith only [H.tp hd he,hu,cap_le A (other e i)])
  rw [hq,Nat.cast_ofNat] at hy2
  unfold Pload at hl
  have h (e) (he : e ∈ X.E i) : 2 - X.wt e ≤ X.child i e := by
    obtain ⟨b,hb,hn,hm⟩ := mass_two (g := X.wt) he hq
    have hp := (H.two he hb hn).1
    have hy := H.tp hd hb
    have he' := H.tp hd he
    have hw : 1/3 ≤ X.wt e := by linarith only [hy,hu,hl,hm,cap_le A (other b i)]
    have hc : dynCap A (other e i) = 1 := by
      by_contra hx
      linarith only [hp,hm,hl,hw,hu,he',(terminal_cap H.values hx).1]
    exact ((X.unit_child hc).2 hw).ge
  have hs := sum_le_sum h
  rw [sum_sub_distrib,sum_const,hq,nsmul_eq_mul,Nat.cast_ofNat] at hs
  unfold mass at hy2 hl ⊢
  linarith only [hs,hl,hy2]

private theorem unit_three_edges (hu : dynCap A i = 1) (hd : d ∈ X.T i)
    (hl : X.Pload i + X.wt d = 1) (hq : (X.E i).card = 3) :
    2 + 5/2 * X.wt d ≤ mass (X.child i) (X.E i) := by
  unfold Pload at hl
  have hh := mass_strict (card_pos.mp (show 0 < (X.E i).card by omega))
    (g := X.wt) (a := 2/3 - X.wt d) (fun e he => by
      linarith only [H.tp hd he,hu,cap_le A (other e i)])
  rw [hq,Nat.cast_ofNat] at hh
  by_cases hy : 1/4 ≤ X.wt d
  · have hb := mass_lower (s := X.E i) (g := X.child i) (a := 2/3 + 5/6 * X.wt d)
      (fun e he => H.unit_child_tri hu hd he (by linarith only [hh,hl]) (by linarith only [hy]))
    rw [hq,Nat.cast_ofNat] at hb
    linarith only [hb]
  obtain ⟨e,he,b,hb,hn,hm⟩ := max_pair (show 2 ≤ (X.E i).card by omega) X.wt
  rw [hq,Nat.cast_ofNat] at hm
  have hf := (H.two he hb hn).2 (.inl (by linarith only [hm,hl,hy]))
  have hex : ∃ e ∈ X.E i, dynCap A (other e i) = 1 := by
    by_contra! h
    linarith only [hm,hl,hy,hf,hu,(terminal_cap H.values (h e he)).1,
      (terminal_cap H.values (h b hb)).1]
  obtain ⟨a,ha,hc⟩ := hex
  have hs := mass_lower (s := (X.E i).erase a) (g := X.child i) (a := 1/2 + 3/2 * X.wt d)
    (fun e he => H.unit_child_tri hu hd (mem_erase.mp he).2 (by linarith only [hy]) le_rfl)
  rw [card_erase_of_mem ha,hq] at hs
  norm_num at hs
  linarith only [mass_erase (X.child i) ha,H.child_unit ha hc,hs,X.nn d]

private theorem unit_one_tri (hu : dynCap A i = 1) (ht : X.Tight i)
    (hk : (X.T i).card = 1) :
    2 + 5/2 * X.Rload i ≤ mass (X.child i) (X.E i) := by
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (X.T i).card by omega)
  have hl := unit_load hu ht
  rw [Rload,mass_one hd hk] at hl ⊢
  have hq : 2 ≤ (X.E i).card := by
    by_contra! hn
    rcases (X.E i).eq_empty_or_nonempty with he|⟨e,he⟩
    · rw [Pload,he,mass_empty] at hl
      linarith only [H.tri_small hd,hl]
    have hc := card_pos.mpr (show (X.E i).Nonempty from ⟨e,he⟩)
    rw [Pload,mass_one he (by omega)] at hl
    linarith only [hl,hu,H.tp hd he,cap_le A (other e i)]
  rcases (by omega : (X.E i).card = 2 ∨ (X.E i).card = 3 ∨ 4 ≤ (X.E i).card) with h|h|h
  · exact H.unit_two_edges hu hd hl h
  · exact H.unit_three_edges hu hd hl h
  have hb := mass_count h (by linarith only [X.nn d] : 0 ≤ 1/2 + 5/8 * X.wt d)
    (g := X.child i) fun e he => H.unit_child_tri hu hd he
      (by linarith only [H.tri_small hd]) (by linarith only [X.nn d])
  rw [Nat.cast_ofNat] at hb
  linarith only [hb]

theorem unit_root (hu : dynCap A i = 1) (ht : X.Tight i) (hk : (X.T i).Nonempty) :
    9/2 ≤ X.fund i := by
  rw [fund,X.unit_base hu]
  have hl := unit_load hu ht
  have hh := card_pos.mpr hk
  rcases (by omega : (X.T i).card = 1 ∨ (X.T i).card = 2 ∨ (X.T i).card = 3 ∨
      4 ≤ (X.T i).card) with h|h|h|h
  · rw [h,Nat.cast_one]; linarith only [hl,H.unit_one_tri hu ht h]
  · rw [h,Nat.cast_ofNat]; linarith only [hl,H.unit_two_tri hu ht h]
  · rw [h,Nat.cast_ofNat]; linarith only [hl,H.unit_three_tri hu ht h]
  have h4 : (4:ℝ) ≤ (X.T i).card := by exact_mod_cast h
  linarith only [h4,X.p_nn i,hl,H.children_nn (Subset.rfl : X.E i ⊆ _)]

/-! The auxiliary trees and nonunit roots. -/

theorem auxiliary (hd : d ∈ X.T i) (he : e ∈ X.L i) (hj : j ∈ e.items)
    (ht : X.Tight j) :
    e.items.card = 3 ∧ 1/2 + 3 * X.wt e ≤ X.fund j := by
  obtain ⟨q,K,rfl,t,hk⟩ := T_col hd
  obtain ⟨v,hv,rfl,hc,hx⟩ := L_col he
  obtain ⟨h3,hu⟩ := H.values.larger q K t.1 t.2 v hv hc i hx hk
  refine ⟨h3,?_⟩
  have hl := (H.exceptional t hk hv hc hx).1
  have hm := cap_large hv hc hj
  have hh : 1/3 + 2 * X.wt (.inl v) < dynCap A j :=
    by linarith only [hl,hm,v.lt_add hj,tri_pos hd]
  have hy : dynCap A j < 2/3 := hm.trans_lt (hu j hj).2
  have hs := X.tight_eq ht
  have hb := H.base_nonunit (show dynCap A j ≠ 1 by linarith only [hy])
  have hmid : 1/3 < dynCap A j := by linarith only [hh,X.nn (.inl v)]
  have hm' := (mul_le_mul_of_nonneg_right (floor_mid hmid)
    (add_nonneg (X.z_nn j) (X.r_nn j))).trans hb
  unfold fund
  rcases (X.E j).eq_empty_or_nonempty with hz|⟨a,ha⟩
  · rw [Pload,hz,mass_empty] at hs
    rw [Pload,hz,mass_empty,mass_empty]
    linarith only [hs,hm',hh]
  have hx' := H.edge ha
  have hc' : 1/3 < dynCap A (other a j) := by linarith only [hx',hy,X.nn a]
  have hm'' : X.child j a ≤ mass (X.child j) (X.E j) :=
    single_le_sum (fun b hb => by linarith only [H.child_min hb]) ha
  linarith only [hx',hs,hm',hm'',H.child_mid ha hc',X.z_nn j,X.r_nn j,(H.exception hd he).2.2]

theorem nonunit_child (hi : dynCap A i ≠ 1) (hd : d ∈ X.T i) (he : e ∈ X.E i) :
    5/3 - dynCap A i + X.wt d ≤ X.child i e := by
  have hh := H.tp hd he
  have hm := (H.tiny hi hd).2.1
  have hc : 2/3 < dynCap A (other e i) := by linarith only [hh,hm,X.nn d,X.nn e]
  by_cases hu : dynCap A (other e i) = 1
  · linarith only [hh,hu,(X.unit_child (d := e) hu).1]
  rcases H.child_nonunit he hu (by linarith only [hc]) with heq|hs
  · rw [floor_top hc] at heq
    linarith only [heq,hh,hm,X.nn d]
  linarith only [hh,hs.1]

end Accounting

namespace Packing
def share (X : Packing A) (d : Column inst) := 1/4 + 3/2 * X.wt d
def award (X : Packing A) (i : I) := mass X.share (X.L i)

theorem share_nn (X : Packing A) (d : Column inst) : 0 ≤ X.share d := by
  unfold share
  linarith only [X.nn d]

theorem award_eq (X : Packing A) (i : I) :
    X.award i = (X.L i).card / 4 + 3/2 * X.Zload i := by
  unfold award share Zload mass
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  ring

end Packing

/-- The isolated one-triangle case. Simultaneous upper bounds on the
largest incident triple weight force at least seven incident triples. -/
theorem isolated_root {n : ℕ} {y z w : ℝ} (hy : 0 < y) (hy' : y < 1/6)
    (hz : 1/3 < z) (hw : 0 ≤ w) (hn : z ≤ n * w)
    (h1 : 2*w ≤ z - 1/3) (h2 : 2*w ≤ 1/6 - y) :
    3 + 3/2 * y ≤ 3*z + n/4 := by
  have h7 : 7 ≤ n := by
    by_contra! hh
    have h6 : (n:ℝ) ≤ 6 := by exact_mod_cast (show n ≤ 6 by omega)
    linarith only [hn,h1,h2,hy,mul_le_mul_of_nonneg_right h6 hw]
  rcases (by omega : n = 7 ∨ n = 8 ∨ 9 ≤ n) with h|h|h
  · rw [h,Nat.cast_ofNat] at hn ⊢
    linarith only [hn,h1,h2]
  · rw [h,Nat.cast_ofNat] at hn ⊢
    linarith only [hn,h1,h2]
  have h9 : (9:ℝ) ≤ n := by exact_mod_cast h
  linarith only [hz,h9,hy']

namespace Accounting
variable (H : Accounting Z X)
include H

theorem triple_count (hd : d ∈ X.T i) :
    X.Zload i ≤ (X.L i).card * (1/12) := by
  exact mass_const fun e he => (H.exception hd he).2.2.le

private theorem isolated (hi : dynCap A i ≠ 1) (hd : d ∈ X.T i)
    (hl : X.Zload i + X.wt d = dynCap A i) :
    3 + 3/2 * X.wt d ≤ 3 * X.Zload i + (X.L i).card / 4 := by
  have hm := H.tiny hi hd
  have hz : 1/3 < X.Zload i := by linarith only [hl,hm.2.2.2]
  rcases (X.L i).eq_empty_or_nonempty with he|he
  · rw [Zload,he,mass_empty] at hz
    norm_num at hz
  obtain ⟨e,he,hmax⟩ := exists_max_image _ X.wt he
  obtain ⟨h1,h2,_⟩ := H.exception hd he
  exact isolated_root (tri_pos hd) hm.2.2.1 hz (X.nn e) (mass_const hmax)
    (by linarith only [h1,hl]) (by linarith only [h1,h2])

private theorem at_least_three (hd : d ∈ X.T i) (hz : 1/6 < X.Zload i) :
    (3:ℝ) ≤ (X.L i).card := by
  have hh := H.triple_count hd
  have h2 : (2:ℝ) < (X.L i).card := by linarith only [hz,hh]
  exact_mod_cast (show 3 ≤ (X.L i).card from (show 2 < (X.L i).card by exact_mod_cast h2))

private theorem at_least_five (hd : d ∈ X.T i) (hz : 1/3 < X.Zload i) :
    (5:ℝ) ≤ (X.L i).card := by
  have hh := H.triple_count hd
  have h4 : (4:ℝ) < (X.L i).card := by linarith only [hz,hh]
  exact_mod_cast (show 5 ≤ (X.L i).card from (show 4 < (X.L i).card by exact_mod_cast h4))

private theorem count_two (hd : d ∈ X.T i) (hz : 2/3 - dynCap A i + X.wt d < X.Zload i)
    (hc : dynCap A i < 2/3) : (3:ℝ) ≤ (X.L i).card := by
  suffices h : 3 ≤ (X.L i).card by exact_mod_cast h
  by_contra! hn
  rcases (X.L i).eq_empty_or_nonempty with he|he
  · rw [Zload,he,mass_empty] at hz
    linarith only [hz,hc,X.nn d]
  obtain ⟨e,he,hmax⟩ := exists_max_image _ X.wt he
  have hm := mass_upper (show (X.L i).card ≤ 2 by omega) (X.nn e) hmax
  rw [Nat.cast_ofNat] at hm
  unfold Zload at hz
  linarith only [hz,hm,(H.exception hd he).2.1,X.nn d]

private theorem root_floor (hi : dynCap A i ≠ 1) (hd : d ∈ X.T i) :
    X.Pload i + 3 * X.Zload i + (X.L i).card / 4 + 3/2 * (X.T i).card -
      3/2 * X.Rload i + (X.E i).card * (5/3 - dynCap A i + X.wt d) ≤
        X.fund i + X.award i := by
  have hm := (mul_le_mul_of_nonneg_right (floor_mid (H.tiny hi hd).1)
    (X.z_nn i)).trans (larger_ge H.values X i)
  have he := mass_lower (g := X.child i) (s := X.E i) (fun e he => H.nonunit_child hi hd he)
  rw [fund,base,transfer,X.award_eq]
  linarith only [hm,he]

private theorem few_edges (hd : d ∈ X.T i) {m : ℕ} (hq : (X.E i).card = m)
    (hm : 0 < m) :
    X.Pload i < m * (dynCap A i - 1/3 - X.wt d) := by
  rw [← hq] at hm ⊢
  exact mass_strict (card_pos.mp hm) fun e he => by
    linarith only [H.tp hd he,cap_le A (other e i)]

private theorem root_one (hi : dynCap A i ≠ 1) (ht : X.Tight i) (hd : d ∈ X.T i)
    (hk : (X.T i).card = 1) : 9/2 ≤ X.fund i + X.award i := by
  have h := H.root_floor hi hd
  have hl := X.tight_eq ht
  have he : X.Rload i = X.wt d := mass_one hd hk
  rw [hk,Nat.cast_one,he] at h
  rw [he] at hl
  have hc := (H.tiny hi hd).2.1
  have hy := (H.tiny hi hd).2.2.1
  rcases (by omega : (X.E i).card = 0 ∨ (X.E i).card = 1 ∨ (X.E i).card = 2 ∨
      3 ≤ (X.E i).card) with hq|hq|hq|hq
  · rw [hq,Nat.cast_zero] at h
    have hz : X.Pload i = 0 := by rw [Pload,card_eq_zero.mp hq,mass_empty]
    have hm := H.isolated hi hd (by linarith only [hz,hl])
    linarith only [hz,h,hm]
  · have hp := H.few_edges hd hq (by decide)
    rw [Nat.cast_one] at hp
    rw [hq,Nat.cast_one] at h
    have hn := H.at_least_five hd (by linarith only [hp,hl])
    linarith only [hl,h,hp,hy,hn]
  · have hp := H.few_edges hd hq (by decide)
    rw [Nat.cast_ofNat] at hp
    rw [hq,Nat.cast_ofNat] at h
    have hn := H.count_two hd (by linarith only [hp,hl]) hc
    linarith only [hl,h,hy,hn,hc,X.z_nn i]
  have hq' : (3:ℝ) ≤ (X.E i).card := by exact_mod_cast hq
  have hm := mul_le_mul_of_nonneg_right hq' (show 0 ≤ 5/3 - dynCap A i + X.wt d by
    linarith only [hc,X.nn d])
  linarith only [hl,h,hm,hc,X.nn d,X.z_nn i,Nat.cast_nonneg (α := ℝ) (X.L i).card]

private theorem root_two (hi : dynCap A i ≠ 1) (ht : X.Tight i) (hd : d ∈ X.T i)
    (hk : (X.T i).card = 2) : 9/2 ≤ X.fund i + X.award i := by
  have h := H.root_floor hi hd
  rw [hk,Nat.cast_ofNat] at h
  have hl := X.tight_eq ht
  have hc := (H.tiny hi hd).2.1
  obtain ⟨e,he,hn,hs⟩ := mass_two (g := X.wt) hd hk
  change X.Rload i = X.wt d + X.wt e at hs
  have hy := (H.tiny hi hd).2.2.1
  have hu := (H.tiny hi he).2.2.1
  rcases (by omega : (X.E i).card = 0 ∨ (X.E i).card = 1 ∨ 2 ≤ (X.E i).card) with hq|hq|hq
  · rw [hq,Nat.cast_zero] at h
    have hz : X.Pload i = 0 := by rw [Pload,card_eq_zero.mp hq,mass_empty]
    have hv : 1/3 < X.Zload i := by linarith only [hl,hz,hs,(H.tt hd he hn).2]
    linarith only [h,hz,hv,H.at_least_five hd hv,hs,hy,hu]
  · have hp := H.few_edges hd hq (by decide)
    rw [Nat.cast_one] at hp
    rw [hq,Nat.cast_one] at h
    have hv : 1/6 < X.Zload i := by linarith only [hl,hp,hs,hu]
    linarith only [h,hv,H.at_least_three hd hv,hl,hs,hy,hu,X.nn d]
  have hq' : (2:ℝ) ≤ (X.E i).card := by exact_mod_cast hq
  have hm := mul_le_mul_of_nonneg_right hq' (show 0 ≤ 5/3 - dynCap A i + X.wt d by
    linarith only [hc,X.nn d])
  linarith only [h,hl,hc,hm,hs,hy,hu,X.nn d,X.z_nn i,Nat.cast_nonneg (α := ℝ) (X.L i).card]

private theorem root_three (hi : dynCap A i ≠ 1) (ht : X.Tight i) (hd : d ∈ X.T i)
    (hk : (X.T i).card = 3) : 9/2 ≤ X.fund i + X.award i := by
  have h := H.root_floor hi hd
  have hl := X.tight_eq ht
  have hc := (H.tiny hi hd).2.1
  have hr : X.Rload i < (X.T i).card * (1/6) :=
    mass_strict ⟨d,hd⟩ fun e he => (H.tiny hi he).2.2.1
  have hs := (H.tri_load (show 2 ≤ (X.T i).card by omega)).2
  rw [hk,Nat.cast_ofNat] at h hr hs
  rcases (X.E i).eq_empty_or_nonempty with hq|hq
  · rw [hq,card_empty,Nat.cast_zero] at h
    have hz : X.Pload i = 0 := by rw [Pload,hq,mass_empty]
    have hv : 1/6 < X.Zload i := by linarith only [hz,hl,hs,hc]
    linarith only [h,hz,hv,H.at_least_three hd hv,hr]
  have hq' : (1:ℝ) ≤ (X.E i).card := by exact_mod_cast (show 1 ≤ _ from card_pos.mpr hq)
  have hm := mul_le_mul_of_nonneg_right hq' (show 0 ≤ 5/3 - dynCap A i + X.wt d by
    linarith only [hc,X.nn d])
  linarith only [h,hl,hm,hr,X.nn d,X.z_nn i,Nat.cast_nonneg (α := ℝ) (X.L i).card]

theorem nonunit_root (hi : dynCap A i ≠ 1) (ht : X.Tight i) (hk : (X.T i).Nonempty) :
    9/2 ≤ X.fund i + X.award i := by
  have hh := card_pos.mpr hk
  obtain ⟨d,hd⟩ := hk
  rcases (by omega : (X.T i).card = 1 ∨ (X.T i).card = 2 ∨ (X.T i).card = 3 ∨
      4 ≤ (X.T i).card) with h|h|h|h
  · exact H.root_one hi ht hd h
  · exact H.root_two hi ht hd h
  · exact H.root_three hi ht hd h
  have h4 : (4:ℝ) ≤ (X.T i).card := by exact_mod_cast h
  have hm := H.root_floor hi hd
  have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) (X.E i).card)
    (show 0 ≤ 5/3 - dynCap A i + X.wt d by linarith only [cap_le A i,X.nn d])
  linarith only [h4,hm,he,X.r_le i,cap_le A i,X.p_nn i,X.z_nn i,
    Nat.cast_nonneg (α := ℝ) (X.L i).card]

theorem root (ht : X.Tight i) (hk : (X.T i).Nonempty) :
    9/2 ≤ X.fund i + X.award i := by
  by_cases hi : dynCap A i = 1
  · exact (H.unit_root hi ht hk).trans (le_add_of_nonneg_right (NN.nonneg X.share_nn _))
  exact H.nonunit_root hi ht hk

end Accounting

/-! Sum the local inequalities. Transfer half the edge weight plus the
net branch promise from the matched endpoint of a pair to its other endpoint. -/

namespace Packing.Assignment
variable (F : X.Assignment)

def flow (i : I) (d : Column inst) : ℝ :=
  if F.pick d = i then -(X.wt d / 2 + X.promise i d) else X.wt d / 2 + X.child i d

def balance (i : I) := X.potential i + mass (F.flow i) (X.E i)

theorem cancel (hd : d ∈ X.edges) : ∑ i ∈ d.items, F.flow i d = 0 := by
  let i := F.pick d
  have hi : d ∈ X.E i := mem_filter.mpr ⟨hd,F.mem d (edge_mem hd)⟩
  obtain ⟨_,he,hn,h⟩ := edge_other hi
  rw [h,sum_pair hn]
  change F.flow i d + F.flow (other d i) d = 0
  simp only [flow,show F.pick d = i from rfl,ite_true,ite_eq_right hn,child,he,neg_add_cancel]

theorem total : ∑ i, F.balance i = ∑ i, X.potential i := by
  simp only [balance,mass,E,sum_add_distrib]
  rw [touch_sum, sum_eq_zero (fun _ hd => F.cancel hd), add_zero]

theorem from_children {s : Finset (Column inst)} (h : ∀ d ∈ s, F.pick d ≠ i) :
    mass (F.flow i) s = mass X.wt s / 2 + mass (X.child i) s := by
  have he (d) (hd : d ∈ s) : F.flow i d = X.wt d / 2 + X.child i d := ite_eq_right (h d hd)
  unfold mass
  rw [sum_congr rfl he,sum_add_distrib]
  simp only [div_eq_mul_inv,← sum_mul]

theorem at_root (hd : d ∈ X.others) : F.balance (F.pick d) = X.fund (F.pick d) := by
  have h (e) (he : e ∈ X.E (F.pick d)) : F.pick e ≠ F.pick d := by
    intro eq
    have he' := E_mem he
    have hn := F.inj (edge_mem he') (other_mem hd) eq
    exact other_card hd (hn ▸ edge_card he')
  rw [balance,F.from_children h,potential,fund,Pload]
  ring

theorem balance_nn (H : Accounting Z X) (i : I) : 0 ≤ F.balance i := by
  by_cases hx : ∃ d ∈ X.E i, F.pick d = i
  · obtain ⟨d,hd,he⟩ := hx
    have ht : X.Tight i := he ▸ F.tight d (edge_mem (E_mem hd))
    have hh (e) (he' : e ∈ (X.E i).erase d) : F.pick e ≠ i := by
      obtain ⟨hn,he'⟩ := mem_erase.mp he'
      exact fun h => hn (F.inj (edge_mem (E_mem he')) (edge_mem (E_mem hd)) (h.trans he.symm))
    have hs := mass_erase X.wt hd
    change _ + _ = X.Pload i at hs
    have hflow : F.flow i d = -(X.wt d / 2 + X.promise i d) := ite_eq_left he
    rw [balance,← mass_erase (F.flow i) hd,F.from_children hh,hflow,potential]
    linarith only [hs,H.branch ht hd]
  push Not at hx
  rw [balance,F.from_children hx,potential,show mass X.wt (X.E i) = X.Pload i from rfl]
  linarith only [H.base_nn i,X.p_nn i,H.children_nn (Subset.rfl : X.E i ⊆ _)]

/-- Internal transfers cancel in any component or branch. -/
theorem subtotal (S : Finset I) :
    mass F.balance S = mass X.potential S +
      ∑ e ∈ X.edges, ∑ i ∈ e.items ∩ S, F.flow i e := by
  simp only [mass,balance,E,touch,sum_add_distrib,sum_filter]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by rw [inter_comm,← filter_mem_eq_inter,sum_filter]

theorem internal (hd : d ∈ X.edges) (h : ∀ i ∈ d.items, i ∈ S → d.items ⊆ S) :
    ∑ i ∈ d.items ∩ S, F.flow i d = 0 := by
  rcases (d.items ∩ S).eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [he,sum_empty]
  obtain ⟨hi,hj⟩ := mem_inter.mp hi
  rw [inter_eq_left.mpr (h i hi hj)]
  exact F.cancel hd

theorem tree_fund (H : Accounting Z X) (hd : d ∈ X.others) :
    X.fund (F.pick d) ≤ mass X.potential (X.block (F.pick d)) := by
  let S := X.block (F.pick d)
  have he (e) (he : e ∈ X.edges) : (∑ i ∈ e.items ∩ S, F.flow i e) = 0 := by
    apply F.internal he
    intro i hi hs
    have hm : e ∈ X.E i := mem_filter.mpr ⟨he,hi⟩
    have eq := (edge_other hm).2.2.2
    have hx := X.edge_block (show X.Edge i (other e i) from ⟨e,he,eq⟩)
    have hh : other e i ∈ S := by
      have he' : S = X.block (other e i) := (X.same_block hs).symm.trans hx
      rw [he']
      exact X.here _
    rw [eq]
    exact insert_subset hs (singleton_subset_iff.mpr hh)
  have hh := F.subtotal S
  rw [sum_eq_zero he,add_zero] at hh
  rw [← F.at_root hd,← hh]
  exact single_le_sum (fun i _ => F.balance_nn H i) (X.here _)

/-- The descendant side of a cut edge has exactly one outgoing payment.
This is the branch bound in subtree-sum form. -/
theorem branch_potential (H : Accounting Z X) (hd : d ∈ X.edges)
    (hcut : d.items ∩ S = {F.pick d})
    (hs : ∀ e ∈ X.edges, e ≠ d → ∀ i ∈ e.items, i ∈ S → e.items ⊆ S) :
    X.promise (F.pick d) d ≤ mass X.potential S - X.wt d / 2 := by
  have hn : 0 ≤ mass F.balance S := sum_nonneg fun i _ => F.balance_nn H i
  rw [F.subtotal,sum_eq_single_of_mem d hd,hcut,sum_singleton,flow,ite_eq_left rfl] at hn
  · linarith only [hn]
  exact fun e he hne => F.internal he (hs e he hne)

/-- Orient each edge towards its matched endpoint. -/
inductive Desc (F : X.Assignment) (i : I) : I → Prop
  | refl : Desc F i i
  | step {j : I} {e : Column inst} : Desc F i j → e ∈ X.E j → F.pick e ≠ j →
      Desc F i (F.pick e)

open scoped Classical in
def below (i : I) := univ.filter (F.Desc i)

theorem below_iff : j ∈ F.below i ↔ F.Desc i j := by simp [below]

theorem last_step (h : F.Desc i j) :
    j = i ∨ ∃ e ∈ X.edges, F.pick e = j ∧ e.items ⊆ F.below i := by
  cases h with
  | refl => exact .inl rfl
  | @step k e h he hn =>
    have hh := (edge_other he).2.2.2
    have hp := F.mem e (edge_mem (E_mem he))
    rw [hh] at hp
    have hx := (mem_insert.mp hp).resolve_left hn
    refine .inr ⟨e,E_mem he,rfl,?_⟩
    rw [hh,← mem_singleton.mp hx]
    exact insert_subset (F.below_iff.mpr h) (singleton_subset_iff.mpr
      (F.below_iff.mpr (.step h he hn)))

theorem closed_edge (he : e ∈ X.edges) (hn : F.pick e ≠ i)
    (j) (hj : j ∈ e.items) (hb : j ∈ F.below i) : e.items ⊆ F.below i := by
  have h := F.below_iff.mp hb
  by_cases hj' : F.pick e = j
  · obtain ⟨a,ha,he',hs⟩ := (F.last_step h).resolve_left (fun h' => hn (hj'.trans h'))
    exact (F.inj (edge_mem ha) (edge_mem he) (he'.trans hj'.symm)) ▸ hs
  have he' : e ∈ X.E j := mem_filter.mpr ⟨he,hj⟩
  have hh := (edge_other he').2.2.2
  have hp := F.mem e (edge_mem he)
  rw [hh] at hp
  rw [hh,← mem_singleton.mp ((mem_insert.mp hp).resolve_left hj')]
  exact insert_subset hb (singleton_subset_iff.mpr (F.below_iff.mpr (.step h he' hj')))

private theorem closed_path (hp : X.Path i j)
    (hs : ∀ e ∈ X.edges, ∀ k ∈ e.items, k ∈ S → e.items ⊆ S) : i ∈ S ↔ j ∈ S := by
  induction hp with
  | rel a b he =>
    obtain ⟨d,hd,he⟩ := he
    have ha : a ∈ d.items := by simp [he]
    have hb : b ∈ d.items := by simp [he]
    exact ⟨fun h => hs d hd a ha h hb,fun h => hs d hd b hb h ha⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

theorem away (hd : d ∈ X.others) (he : e ∈ X.edges) : F.pick e ≠ F.pick d := by
  intro heq
  have hh := F.inj (edge_mem he) (other_mem hd) heq
  exact other_card hd (hh ▸ edge_card he)

/-- Every nonroot in the assigned component has a parent edge. -/
theorem parent (hd : d ∈ X.others) (hi : i ∈ X.block (F.pick d)) (hn : i ≠ F.pick d) :
    ∃ e ∈ X.E i, F.pick e = i := by
  have h := closed_path (X.mem_block.mp hi) (S := F.below (F.pick d))
    (fun _ he => F.closed_edge he (F.away hd he))
  have hx := F.below_iff.mp (h.mp (F.below_iff.mpr .refl))
  obtain ⟨e,he,he',_⟩ := (F.last_step hx).resolve_left hn
  exact ⟨e,mem_filter.mpr ⟨he,he' ▸ F.mem _ (edge_mem he)⟩,he'⟩

theorem branch_cut (hd : d ∈ X.others) (he : e ∈ X.edges)
    (hi : F.pick e ∈ X.block (F.pick d)) :
    e.items ∩ F.below (F.pick e) = {F.pick e} := by
  have hm := F.mem e (edge_mem he)
  have hb : F.pick e ∈ F.below (F.pick e) := F.below_iff.mpr .refl
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_inter.mpr ⟨hm,hb⟩))
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_inter.mp hj
  apply mem_singleton.mpr
  by_contra hn
  have hh : {j,F.pick e} = e.items := eq_of_subset_of_card_le
    (insert_subset hj (singleton_subset_iff.mpr hm)) (by rw [card_pair hn,edge_card he])
  have hs : e.items ⊆ F.below (F.pick e) := by
    rw [← hh]
    exact insert_subset hj' (singleton_subset_iff.mpr hb)
  have hc (a) (ha : a ∈ X.edges) (k) (hk : k ∈ a.items) (h : k ∈ F.below (F.pick e)) :
      a.items ⊆ F.below (F.pick e) := by
    by_cases heq : F.pick a = F.pick e
    · exact (F.inj (edge_mem ha) (edge_mem he) heq).symm ▸ hs
    exact F.closed_edge ha heq _ hk h
  have hr := (closed_path (X.mem_block.mp hi) hc).mpr hb
  obtain ⟨a,ha,heq,_⟩ := (F.last_step (F.below_iff.mp hr)).resolve_left (F.away hd he).symm
  exact F.away hd ha heq

/-- The net contribution A of a nonroot branch, including the leaf and
unit-parent refinements of the branch lemma. -/
theorem branch_estimates (H : Accounting Z X) (hd : d ∈ X.others) (he : e ∈ X.edges)
    (hi : F.pick e ∈ X.block (F.pick d)) :
    let j := F.pick e
    let c := dynCap A j
    let p := X.wt e
    let a := mass X.potential (F.below j) - p/2
    9/80 ≤ a ∧
    (c = 1 → 3/2 - p ≤ a ∧ 1 ≤ a ∧ (1/3 ≤ p → 2 - p ≤ a)) ∧
    (c ≤ 1/3 → 27/40 * (c-p) ≤ a) ∧
    (1/3 < c → c ≠ 1 → c-p ≤ a ∧
      ((X.E j).card = 1 → floorCoeff c * (c-p) ≤ a) ∧
      (dynCap A (other e j) = 1 → 1 < (X.E j).card → 7/6 ≤ a ∧ (2/3 < c → 3/2 ≤ a))) := by
  have h := F.branch_potential H he (F.branch_cut hd he hi) (fun _ hb hn =>
    F.closed_edge hb (fun heq => hn (F.inj (edge_mem hb) (edge_mem he) heq)))
  have hp : e ∈ X.E (F.pick e) := mem_filter.mpr ⟨he,F.mem _ (edge_mem he)⟩
  obtain ⟨ho,ho',_⟩ := edge_other hp
  have hc := H.child_min ho
  have hu := H.child_unit ho
  have hm := H.child_mid ho
  have hs := X.unit_child (i := other e (F.pick e)) (d := e)
  simp only [child,ho'] at hc hu hm hs
  dsimp only
  refine ⟨hc.trans h,fun h1 => ⟨(hs h1).1.trans h,(hu h1).trans h,
    fun h2 => ((hs h1).2 h2).ge.trans h⟩,fun h1 => ?_,fun h1 h2 =>
      ⟨(hm h1).trans h,fun h3 => ?_,fun h3 h4 => ?_⟩⟩
  · have hn : dynCap A (F.pick e) ≠ 1 := by linarith only [h1]
    simpa only [promise,ite_eq_right hn,ite_eq_left h1] using h
  · simpa only [promise,ite_eq_right h2,ite_eq_right h1.not_ge,ite_eq_left h3.le] using h
  simp only [promise,ite_eq_right h2,ite_eq_right h1.not_ge,ite_eq_right h4.not_ge,
    ite_eq_left h3] at h
  split at h
  · exact ⟨by linarith only [h],fun _ => h⟩
  rename_i hn
  exact ⟨h,fun h' => (hn h').elim⟩

/-- One root per triangle. Only the two items different from the
assigned auxiliary root can receive shares from a positive triple. -/
def recipients (e : Column inst) := X.tris.filter fun d => F.pick d ∈ e.items

theorem recipients_le (he : e ∈ X.big) (hc : e.items.card = 3) :
    (F.recipients e).card ≤ 2 := by
  have hb := other_mem (big_mem he)
  have hl : (F.recipients e).card ≤ (e.items.erase (F.pick e)).card := by
    apply card_le_card_of_injOn F.pick
    · intro d hd
      obtain ⟨hd,hm⟩ := mem_filter.mp hd
      refine mem_erase.mpr ⟨fun hh => ?_,hm⟩
      have eq := F.inj (other_mem (tri_mem hd)) hb hh
      exact (mem_filter.mp hd).2 (eq.symm ▸ (mem_filter.mp he).2)
    exact F.inj.mono (fun _ hd => other_mem (tri_mem (mem_filter.mp hd).1))
  rw [card_erase_of_mem (F.mem _ hb),hc] at hl
  exact hl

theorem root_tri (hd : d ∈ X.tris) : d ∈ X.T (F.pick d) :=
  mem_filter.mpr ⟨hd,F.mem _ (other_mem (tri_mem hd))⟩

theorem disjoint_trees (hd : d ∈ X.others) (he : e ∈ X.others) (hn : d ≠ e) :
    Disjoint (X.block (F.pick d)) (X.block (F.pick e)) :=
  disjoint_left.mpr fun _ hi hj => hn (F.separate d hd e he
    ((X.same_block hi).symm.trans (X.same_block hj)))

theorem unit_tree (H : Accounting Z X) (hd : d ∈ X.tris) (hu : dynCap A (F.pick d) = 1) :
    9/2 ≤ mass X.potential (X.block (F.pick d)) :=
  (H.unit_root hu (F.tight _ (other_mem (tri_mem hd))) ⟨d,F.root_tri hd⟩).trans
    (F.tree_fund H (tri_mem hd))

theorem nonunit_tree (H : Accounting Z X) (hd : d ∈ X.tris) (hu : dynCap A (F.pick d) ≠ 1) :
    9/2 ≤ mass X.potential (X.block (F.pick d)) + X.award (F.pick d) :=
  (H.nonunit_root hu (F.tight _ (other_mem (tri_mem hd))) ⟨d,F.root_tri hd⟩).trans
    (add_le_add (F.tree_fund H (tri_mem hd)) le_rfl)

theorem auxiliary_tree (H : Accounting Z X) (hd : d ∈ X.T i) (he : e ∈ X.L i) :
    1/2 + 3 * X.wt e ≤ mass X.potential (X.block (F.pick e)) ∧
    (F.recipients e).card ≤ 2 := by
  have hb := other_mem (big_mem (L_mem he))
  obtain ⟨hc,hh⟩ := H.auxiliary hd he (F.mem _ hb) (F.tight _ hb)
  exact ⟨hh.trans (F.tree_fund H (big_mem (L_mem he))), F.recipients_le (L_mem he) hc⟩

theorem split_aux (H : Accounting Z X) (he : e ∈ X.big) :
    X.share e * (F.recipients e).card ≤ X.fund (F.pick e) := by
  rcases (F.recipients e).eq_empty_or_nonempty with hz|⟨d,hd⟩
  · rw [hz,card_empty,Nat.cast_zero,mul_zero,← F.at_root (big_mem he)]
    exact F.balance_nn H _
  obtain ⟨hd,hi⟩ := mem_filter.mp hd
  have he' : e ∈ X.L (F.pick d) := mem_filter.mpr ⟨he,hi⟩
  have hb := other_mem (big_mem he)
  obtain ⟨hc,hh⟩ := H.auxiliary (F.root_tri hd) he' (F.mem e hb) (F.tight e hb)
  have h2 : ((F.recipients e).card : ℝ) ≤ 2 := by exact_mod_cast F.recipients_le he hc
  apply (mul_le_mul_of_nonneg_left h2 (X.share_nn e)).trans
  rw [share]
  linarith only [hh]

theorem auxiliary_split (H : Accounting Z X) :
    (∑ d ∈ X.tris, X.award (F.pick d)) ≤ ∑ e ∈ X.big, X.fund (F.pick e) := by
  simp only [award,mass,L,touch,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro e he
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact F.split_aux H he

include F in
theorem global_target (H : Accounting Z X) :
    9/2 * X.tris.card ≤ ∑ i, X.potential i := by
  have hl := sum_le_sum (s := X.tris) fun d hd =>
    H.root (F.tight _ (other_mem (tri_mem hd))) ⟨d,F.root_tri hd⟩
  rw [sum_const,nsmul_eq_mul,mul_comm,sum_add_distrib] at hl
  have ht : (∑ d ∈ X.others, X.fund (F.pick d)) ≤ ∑ i, X.potential i := by
    rw [← F.total]
    have hh := sum_le_sum_of_subset_of_nonneg (f := F.balance)
      (subset_univ (X.others.image F.pick)) (fun i _ _ => F.balance_nn H i)
    have hinj : Set.InjOn F.pick ↑X.others := F.inj.mono (fun _ hd => other_mem hd)
    rw [sum_image hinj] at hh
    exact (sum_congr rfl (fun d hd => (F.at_root hd).symm)).trans_le hh
  have hsplit : (∑ d ∈ X.big, X.fund (F.pick d)) + (∑ d ∈ X.tris, X.fund (F.pick d)) =
      ∑ d ∈ X.others, X.fund (F.pick d) :=
    sum_filter_add_sum_filter_not _ _ _
  linarith only [hl,ht,hsplit,F.auxiliary_split H]

end Packing.Assignment

theorem Accounting.packing_bound (H : Accounting Z X) : 6/13 * X.val ≤ A.rank := by
  have hg : 9/2 * X.tris.card ≤ ∑ i, X.potential i := by
    rcases X.tris.eq_empty_or_nonempty with he|⟨d,hd⟩
    · rw [he,card_empty,Nat.cast_zero,mul_zero]
      exact sum_nonneg fun i _ =>
        add_nonneg (div_nonneg (X.p_nn i) (by norm_num)) (H.base_nn i)
    obtain ⟨q,K,rfl,t⟩ := tri_col hd
    obtain ⟨i,_⟩ := card_pos.mp (show 0 < K.card by rw [t.2]; decide)
    let : Nonempty I := ⟨i⟩
    obtain ⟨F⟩ := assignment H.extreme
    exact F.global_target H
  linarith only [hg,X.potential_sum H.values,gram_bound H.values X]

/-- The same induction step handles a deletion (zero explosions, empty
cover) and a paying batch. -/
theorem packing_step (h : Batch A B n U) (X : Packing A)
    (hc : mass (dynCap A) U ≤ 13/6 * n + X.savings U)
    (ih : ∀ Y : Packing B, 6/13 * Y.val ≤ B.rank) :
    6/13 * X.val ≤ A.rank := by
  obtain ⟨Y,hy⟩ := batch_loss h X
  have he : (B.rank : ℝ) + n ≤ A.rank := by exact_mod_cast h.run.le
  linarith only [hc,hy,he,ih Y]

/-- Theorem 2 in the finite rank coordinates of State. The proof only
needs vertex and edge inheritance from the terminal stop. -/
theorem terminal_packing_rank (Z : StoppedState inst Q (f p inst)) (A : State inst)
    (h : State.Sub Z.A A) (pk : Packing A) : 6/13 * pk.val ≤ A.rank := by
  by_cases hd : ∃ v w B, Del A B v w
  · obtain ⟨v,w,B,b⟩ := hd
    have hb : Batch A B 0 ∅ :=
      ⟨.del b,fun _ hv hn => (hn (b.verts.symm ▸ hv)).elim⟩
    exact packing_step hb pk (by simpa using pk.savings_nn ∅)
      (terminal_packing_rank Z B (h.trans b.sub))
  have he (v w) (ha : A.Adj v w) : ∃ B, Blast A B v w :=
    (dichotomy ha).resolve_left (fun ⟨B,b⟩ => hd ⟨v,w,B,b⟩)
  obtain ⟨X,ho,hx⟩ := extreme_optimum A
  apply le_trans (mul_le_mul_of_nonneg_left (ho pk) (by norm_num : (0:ℝ) ≤ 6/13))
  by_cases hb : ∃ B n U, Batch A B n U ∧ 0 < n ∧
      mass (dynCap A) U ≤ 13/6 * n + X.savings U
  · obtain ⟨B,n,U,b,hn,hc⟩ := hb
    exact packing_step b X hc (terminal_packing_rank Z B (h.trans b.run.sub))
  have np : NoPay Z X := ⟨h,he,fun {B n U} b hn => lt_of_not_ge
    (fun hc => hb ⟨B,n,U,b,hn,hc⟩)⟩
  exact Accounting.packing_bound ⟨np,hx⟩
termination_by A.size
decreasing_by
  · exact b.lt
  have := b.run.size_le
  omega

abbrev State.eta (A : State inst) := SantaClausGap.eta A.graph

theorem State.eta_lt_top (A : State inst) : A.eta < ⊤ := A.finite.trans_lt (WithTop.coe_lt_top _)

/-- Theorem 2 for any legal descendant, including the zero-length run. -/
theorem terminal_packing_bound (Z : StoppedState inst Q (f p inst)) (h : Run Z.A A n)
    (hfin : A.eta < ⊤) (pk : Packing A) :
    (6 / 13 : ℝ) * pk.val ≤ (A.eta.untop hfin.ne : ℝ) := by
  have he : A.eta.untop hfin.ne = A.rank :=
    WithTop.coe_injective ((WithTop.coe_untop _ _).trans A.finite)
  rw [he]
  exact terminal_packing_rank Z A h.sub pk

theorem terminal_packing_eta (Z : StoppedState inst Q (f p inst)) (h : Run Z.A A n)
    (pk : Packing A) :
    (↑⌈(6 / 13 : ℝ) * pk.val⌉₊ : WithTop ℕ) ≤ A.eta := by
  rw [State.eta,A.finite]
  exact WithTop.coe_le_coe.mpr (Nat.ceil_le.mpr (terminal_packing_rank Z A h.sub pk))

theorem terminal_stop_eta (Z : StoppedState inst Q (f p inst)) (h : Run Z.A A n)
    (pk : Packing A) :
    (↑(⌈(6 / 13 : ℝ) * pk.val⌉₊ + n) : WithTop ℕ) ≤ Z.A.eta := by
  rw [State.eta,Z.A.finite]
  apply WithTop.coe_le_coe.mpr
  exact (Nat.add_le_add_right (Nat.ceil_le.mpr (terminal_packing_rank Z A h.sub pk)) _).trans h.le

end SantaClausGap

