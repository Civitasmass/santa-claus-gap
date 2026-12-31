module

public import SantaClausGap.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Section 7. We use face size as the grading, so index 0 includes the
empty face. All chains are extended by zero to the full augmented simplex.
This gives a common coordinate space for graphs before and after edge deletion. -/

@[expose] public section

noncomputable section
open Finset
namespace SantaClausGap

namespace Simplicial

variable {V : Type*} [Fintype V]

/-- Coordinates in the full augmented simplex, with one orientation per face.
    A face of cardinality n is in simplicial degree n - 1. -/
abbrev Chain (V : Type*) := Finset V → ℝ

/-- A fixed enumeration orients every face in increasing order. -/
def sign (u : V) (S : Finset V) : ℝ :=
  ∏ v ∈ S, if Fintype.equivFin V v < Fintype.equivFin V u then (-1 : ℝ) else 1

theorem sign_eq (u : V) (S : Finset V) :
    sign u S = (-1 : ℝ) ^ (S.filter fun v =>
      Fintype.equivFin V v < Fintype.equivFin V u).card := by
  simp [sign, prod_ite]

@[simp] theorem sign_mul (u : V) (S : Finset V) : sign u S * sign u S = 1 := by
  rw [sign_eq, ← mul_pow, neg_mul_neg, one_mul, one_pow]

theorem sign_ne (u : V) (S : Finset V) : sign u S ≠ 0 := by
  rw [sign_eq]
  simp

variable [DecidableEq V]

private theorem signs {u v : V} {S : Finset V} (hne : u ≠ v) (hu : u ∉ S) (hv : v ∉ S) :
    sign u S * sign v (insert u S) = -(sign v S * sign u (insert v S)) := by
  unfold sign
  rw [prod_insert hu, prod_insert hv]
  rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne hne) with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h.le)]
    ring
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h.le)]
    ring

/-- The signed term deleting u, on coefficients. -/
def down (u : V) : Chain V →ₗ[ℝ] Chain V where
  toFun c S := if u ∈ S then 0 else sign u S * c (insert u S)
  map_add' c b := by ext S; simp [mul_add, ite_add_ite]
  map_smul' r c := by ext S; simp [mul_left_comm, mul_ite]

/-- Prefix u to a face, killing repetitions. -/
def up (u : V) : Chain V →ₗ[ℝ] Chain V where
  toFun c S := if u ∈ S then sign u (S.erase u) * c (S.erase u) else 0
  map_add' c b := by ext S; simp [mul_add, ite_add_ite]
  map_smul' r c := by ext S; simp [mul_left_comm, mul_ite]

theorem down_apply (u : V) (c : Chain V) (S : Finset V) :
    down u c S = if u ∈ S then 0 else sign u S * c (insert u S) := rfl

theorem up_apply (u : V) (c : Chain V) (S : Finset V) :
    up u c S = if u ∈ S then sign u (S.erase u) * c (S.erase u) else 0 := rfl

@[simp] theorem up_down (u : V) (c : Chain V) (S : Finset V) :
    up u (down u c) S = if u ∈ S then c S else 0 := by
  by_cases h : u ∈ S
  · simp [up_apply, down_apply, h, insert_erase h, ← mul_assoc]
  · simp [up_apply, h]

theorem anticomm_down (u v : V) (c : Chain V) :
    down u (down v c) = - down v (down u c) := by
  ext S
  by_cases h : u = v
  · simp [down_apply, h]
  by_cases hu : u ∈ S
  · simp [down_apply, hu]
  by_cases hv : v ∈ S
  · simp [down_apply, hv]
  simp only [down_apply, Pi.neg_apply, mem_insert, h, Ne.symm h, hu, hv, or_self, ite_false]
  rw [← mul_assoc, signs h hu hv, insert_comm, neg_mul, mul_assoc]

theorem anticomm_up (u v : V) (c : Chain V) :
    down u (up v c) + up v (down u c) = if u = v then c else 0 := by
  ext S
  by_cases h : u = v
  · subst v
    by_cases hu : u ∈ S
    · simp [down_apply, hu]
    · simp [down_apply, up_apply, hu, erase_insert hu, ← mul_assoc]
  by_cases hu : u ∈ S
  · simp [down_apply, up_apply, hu, h]
  by_cases hv : v ∈ S
  · have hu' : u ∉ S.erase v := fun m => hu (erase_subset _ _ m)
    simp only [down_apply, up_apply, h, Ne.symm h, hu, hv, hu', mem_insert, or_true,
      ite_true, ite_false, Pi.add_apply, Pi.zero_apply, erase_insert_of_ne h]
    have hs := signs h hu' (notMem_erase v S)
    rw [insert_erase hv] at hs
    apply mul_left_cancel₀ (sign_ne u (S.erase v))
    rw [mul_add, mul_zero, mul_left_comm _ (sign u S), ← mul_assoc (sign u (S.erase v)), hs,
      mul_left_comm _ (sign v (S.erase v)), ← mul_assoc (sign u (S.erase v)), sign_mul, one_mul,
      neg_mul, mul_neg, ← mul_assoc, mul_left_comm (sign u S) (sign v (S.erase v)),
      sign_mul, mul_one, neg_add_cancel]
  · simp [down_apply, up_apply, h, Ne.symm h, hv]

def weighted (a : V → ℝ) : Chain V →ₗ[ℝ] Chain V := ∑ u, a u • down u

def boundary : Chain V →ₗ[ℝ] Chain V := weighted (fun _ => 1)

theorem weighted_apply (a : V → ℝ) (c : Chain V) :
    weighted a c = ∑ u, a u • down u c := by
  simp [weighted, LinearMap.sum_apply]

theorem boundary_apply (c : Chain V) : boundary c = ∑ u, down u c := by
  simp [boundary, weighted_apply]

theorem boundary_boundary (c : Chain V) : boundary (boundary c) = 0 := by
  have h : boundary (boundary c) = -boundary (boundary c) := by
    simp only [boundary_apply, map_sum, ← sum_neg_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => anticomm_down u v c
  ext S
  have := congrFun h S
  simp only [Pi.neg_apply] at this
  rw [Pi.zero_apply]
  linarith

theorem weighted_up (a : V → ℝ) (v : V) (c : Chain V) :
    weighted a (up v c) + up v (weighted a c) = a v • c := by
  simp only [weighted_apply, map_sum, map_smul, ← sum_add_distrib, ← smul_add,
    anticomm_up, smul_ite, smul_zero, sum_ite_eq', mem_univ, ite_true]

theorem boundary_up (v : V) (c : Chain V) :
    boundary (up v c) + up v (boundary c) = c := by
  simpa only [boundary, one_smul] using weighted_up (fun _ => 1) v c

theorem down_boundary (v : V) (c : Chain V) :
    down v (boundary c) = -boundary (down v c) := by
  rw [boundary_apply, map_sum, boundary_apply, ← sum_neg_distrib]
  exact sum_congr rfl fun u _ => anticomm_down v u c

/-- No two members form an edge. Irreflexivity makes a distinctness premise redundant. -/
def Indep (H : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬H.Adj u v

/-- Augmented chains in degree n - 1 on the independent faces carried by A,
    extended by zero to the full simplex. -/
def chains (H : SimpleGraph V) (A : Set V) (n : ℕ) : Submodule ℝ (Chain V) where
  carrier := {c | ∀ S, c S ≠ 0 → S.card = n ∧ Indep H S ∧ (↑S : Set V) ⊆ A}
  zero_mem' := fun _ h => (h rfl).elim
  add_mem' := by
    intro c b hc hb S h
    by_cases h' : c S = 0
    · exact hb S (by simpa [h'] using h)
    · exact hc S h'
  smul_mem' := by
    intro a c hc S h
    exact hc S fun e => h (by simp [e])

variable {H : SimpleGraph V} {A : Set V} {n : ℕ} {c : Chain V}

omit [Fintype V] [DecidableEq V] in
theorem supported (hc : c ∈ chains H A n) {S : Finset V} (h : c S ≠ 0) :
    S.card = n ∧ Indep H S ∧ (↑S : Set V) ⊆ A := hc S h

omit [Fintype V] [DecidableEq V] in
theorem chains_mono {B : Set V} {G : SimpleGraph V} (hg : G ≤ H) (ha : A ⊆ B) :
    chains H A n ≤ chains G B n := by
  intro c hc S h
  obtain ⟨hs, hi, ht⟩ := supported hc h
  exact ⟨hs, fun u hu v hv e => hi u hu v hv (hg e), ht.trans ha⟩

theorem down_support {u : V} {S : Finset V} (h : down u c S ≠ 0) :
    u ∉ S ∧ c (insert u S) ≠ 0 := by
  by_cases m : u ∈ S
  · simp [down_apply, m] at h
  · exact ⟨m, fun e => h (by simp [down_apply, m, e])⟩

theorem up_support {u : V} {S : Finset V} (h : up u c S ≠ 0) :
    u ∈ S ∧ c (S.erase u) ≠ 0 := by
  by_cases m : u ∈ S
  · exact ⟨m, fun e => h (by simp [up_apply, e])⟩
  · simp [up_apply, m] at h

theorem down_mem (u : V) (hc : c ∈ chains H A (n+1)) : down u c ∈ chains H A n := by
  intro S h
  obtain ⟨hu, h'⟩ := down_support h
  obtain ⟨hs, hi, ht⟩ := supported hc h'
  rw [card_insert_of_notMem hu] at hs
  exact ⟨Nat.succ.inj hs, fun v hv w hw => hi v (mem_insert_of_mem hv) w (mem_insert_of_mem hw),
    fun _ m => ht (mem_insert_of_mem m)⟩

theorem boundary_mem (hc : c ∈ chains H A (n+1)) : boundary c ∈ chains H A n := by
  rw [boundary_apply]
  exact Submodule.sum_mem _ fun u _ => down_mem u hc

theorem boundary_aug (hc : c ∈ chains H A 0) : boundary c = 0 := by
  rw [boundary_apply]
  refine sum_eq_zero fun u _ => ?_
  ext S
  by_contra h
  obtain ⟨hu, h'⟩ := down_support (show down u c S ≠ 0 from h)
  have := (supported hc h').1
  simp [card_insert_of_notMem hu] at this

theorem up_mem {u : V} (hu : u ∈ A) (hi : ∀ v ∈ A, ¬H.Adj u v)
    (hc : c ∈ chains H A n) : up u c ∈ chains H A (n+1) := by
  intro S h
  obtain ⟨hm, h'⟩ := up_support h
  obtain ⟨hs, hind, ht⟩ := supported hc h'
  refine ⟨by rw [← hs, card_erase_add_one hm], ?_, ?_⟩
  · intro v hv w hw e
    by_cases hv' : v = u
    · subst v
      exact hi w (ht (mem_erase.mpr ⟨e.ne.symm, hw⟩)) e
    by_cases hw' : w = u
    · subst w
      exact hi v (ht (mem_erase.mpr ⟨hv', hv⟩)) e.symm
    exact hind v (mem_erase.mpr ⟨hv', hv⟩) w (mem_erase.mpr ⟨hw', hw⟩) e
  · intro v hv
    by_cases e : v = u
    · exact e ▸ hu
    exact ht (mem_erase.mpr ⟨e, hv⟩)

theorem cone_fill {u : V} (hu : u ∈ A) (hi : ∀ v ∈ A, ¬H.Adj u v)
    (hc : c ∈ chains H A n) (hz : boundary c = 0) :
    ∃ y ∈ chains H A (n+1), boundary y = c :=
  ⟨up u c, up_mem hu hi hc, by simpa [hz] using boundary_up u c⟩

/-- The positively oriented basis vector. In particular `face ∅` spans degree -1. -/
def face (S : Finset V) : Chain V := fun T => if S = T then 1 else 0

omit [Fintype V] in
@[simp] theorem face_self (S : Finset V) : face S S = 1 := by simp [face]

omit [Fintype V] in
theorem face_mem {S : Finset V} (hi : Indep H S) (ha : (↑S : Set V) ⊆ A) :
    face S ∈ chains H A S.card := by
  intro T h
  have : S = T := by simpa [face] using h
  subst T
  exact ⟨rfl, hi, ha⟩

omit [Fintype V] in
theorem empty_mem : face ∅ ∈ chains H A 0 := face_mem (by simp [Indep]) (by simp)

@[simp] theorem boundary_empty : boundary (face (∅ : Finset V)) = 0 :=
  boundary_aug (H := ⊥) (A := Set.univ) empty_mem

/-- Alternating deletion in the chosen orientation. By `sign_eq` the exponent
    is the number of vertices strictly preceding u. -/
theorem boundary_face (S : Finset V) :
    boundary (face S) = ∑ u ∈ S, sign u (S.erase u) • face (S.erase u) := by
  rw [boundary_apply]
  calc
    _ = ∑ u ∈ S, down u (face S) := by
      symm
      apply sum_subset (subset_univ S)
      intro u _ hu
      ext T
      have h : S ≠ insert u T := fun e => hu (e.symm ▸ mem_insert_self u T)
      simp [down_apply, face, h]
    _ = _ := by
      refine sum_congr rfl fun u hu => ?_
      ext T
      by_cases h : S.erase u = T
      · subst T
        simp [down_apply, insert_erase hu]
      have hzero : down u (face S) T = 0 := by
        by_contra hn
        obtain ⟨hm, hs⟩ := down_support hn
        have he : S = insert u T := by simpa [face] using hs
        exact h (by rw [he, erase_insert hm])
      simp [hzero, face, h]

/-- The restricted differential from degree n to degree n - 1.
    The outgoing boundary in degree -1 is zero by `boundary_aug`. -/
def differential (H : SimpleGraph V) (n : ℕ) :
    chains H Set.univ (n+1) →ₗ[ℝ] chains H Set.univ n :=
  (boundary.domRestrict (chains H Set.univ (n+1))).codRestrict _ fun c => boundary_mem c.property

theorem differential_comp (H : SimpleGraph V) (n : ℕ) :
    (differential H n).comp (differential H (n+1)) = 0 := by
  apply LinearMap.ext
  intro c
  exact Subtype.ext (boundary_boundary c.val)

/-- Nonzero reduced homology, expressed as a cycle outside the image. -/
def Nonvanishing (H : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ z ∈ chains H Set.univ n, boundary z = 0 ∧
    ¬ ∃ y ∈ chains H Set.univ (n+1), boundary y = z

theorem nonvanishing_iff (H : SimpleGraph V) (n : ℕ) :
    Nonvanishing H n ↔ LinearMap.ker (boundary.domRestrict (chains H Set.univ n)) ≠
      LinearMap.range (differential H n) := by
  constructor
  · rintro ⟨z, hz, hd, hn⟩ he
    have hm : (⟨z, hz⟩ : chains H Set.univ n) ∈ LinearMap.range (differential H n) := by
      rw [← he]
      exact hd
    obtain ⟨y, hy⟩ := hm
    exact hn ⟨y.val, y.property, congrArg Subtype.val hy⟩
  · intro h
    by_contra hn
    apply h
    apply le_antisymm
    · intro z hd
      by_contra hm
      apply hn
      refine ⟨z.val, z.property, hd, ?_⟩
      rintro ⟨y, hy, he⟩
      exact hm ⟨⟨y, hy⟩, Subtype.ext he⟩
    · rintro _ ⟨y, rfl⟩
      exact boundary_boundary y.val

end Simplicial

open Simplicial
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The first face size with nonzero reduced homology, or infinity. -/
def eta (H : SimpleGraph V) : WithTop ℕ := by
  classical
  exact if h : ∃ n, Nonvanishing H n then ↑(Nat.find h) else ⊤

variable {H : SimpleGraph V} {j : ℕ}

theorem eta_le_of_nonvanishing (h : Nonvanishing H j) : eta H ≤ j := by
  classical
  unfold eta
  rw [dite_eq_left (show ∃ n, Nonvanishing H n from ⟨j, h⟩)]
  exact WithTop.coe_le_coe.mpr (Nat.find_min' _ h)

theorem nonvanishing_of_eta (hj : eta H = j) : Nonvanishing H j := by
  classical
  unfold eta at hj
  split at hj
  · rename_i h
    have h' : Nat.find h = j := WithTop.coe_eq_coe.mp hj
    exact h' ▸ Nat.find_spec h
  · exact (WithTop.coe_ne_top hj.symm).elim

theorem fill_of_lt_eta (hj : (j : WithTop ℕ) < eta H) {z : Chain V}
    (hz : z ∈ chains H Set.univ j) (hd : boundary z = 0) :
    ∃ y ∈ chains H Set.univ (j+1), boundary y = z := by
  by_contra hn
  exact hj.not_ge (eta_le_of_nonvanishing ⟨z, hz, hd, hn⟩)

theorem eta_empty (H : SimpleGraph V) [IsEmpty V] : eta H = 0 := by
  refine le_antisymm (eta_le_of_nonvanishing (j := 0) ⟨face ∅, empty_mem, boundary_empty, ?_⟩)
    (by exact bot_le)
  rintro ⟨y, _, he⟩
  have := congrFun he ∅
  simp [boundary_apply] at this

theorem eta_isolated_eq_top (H : SimpleGraph V) (u : V) (hu : ∀ v, ¬H.Adj u v) :
    eta H = ⊤ := by
  by_contra h
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
  obtain ⟨c, hc, hd, hnb⟩ := nonvanishing_of_eta hn.symm
  exact hnb (cone_fill (Set.mem_univ u) (fun v _ => hu v) hc hd)

namespace Simplicial

/-! A map on oriented faces is constructed by filling their boundaries.
This also handles changes of enumeration when passing to a subtype. -/

variable {W : Type*} [Fintype W] [DecidableEq W]
  {U : Set V} {G : SimpleGraph W} {A : Finset V → Set W}

private def extendFaces (f : Finset V → Chain W) : Chain V →ₗ[ℝ] Chain W where
  toFun c := ∑ S, c S • f S
  map_add' _ _ := by simp [add_smul, sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum, mul_smul]

omit [Fintype W] [DecidableEq W] in
private theorem extend_face (f : Finset V → Chain W) (S : Finset V) :
    extendFaces f (face S) = f S := by
  change ∑ T, face S T • f T = _
  simp [face, ite_smul]

theorem expand_chain (c : Chain V) : ∑ S, c S • face S = c := by
  ext T
  simp [face, mul_ite]

omit [Fintype W] [DecidableEq W] in
theorem map_on_faces (F : Chain V →ₗ[ℝ] Chain W) (c : Chain V) :
    F c = ∑ S, c S • F (face S) := by
  simpa only [map_sum, map_smul] using congrArg F (expand_chain c).symm

omit [Fintype W] [DecidableEq W] in
private theorem map_eq_on (F L : Chain V →ₗ[ℝ] Chain W) (c : Chain V)
    (h : ∀ S, c S ≠ 0 → F (face S) = L (face S)) : F c = L c := by
  rw [map_on_faces F, map_on_faces L]
  refine sum_congr rfl fun S _ => ?_
  by_cases hs : c S = 0
  · simp [hs]
  rw [h S hs]

omit [Fintype W] [DecidableEq W] in
private theorem map_mem_on (F : Chain V →ₗ[ℝ] Chain W) (c : Chain V)
    {B : Submodule ℝ (Chain W)} (h : ∀ S, c S ≠ 0 → F (face S) ∈ B) : F c ∈ B := by
  rw [map_on_faces]
  refine B.sum_mem fun S _ => ?_
  by_cases hs : c S = 0
  · simp [hs]
  exact B.smul_mem _ (h S hs)

private theorem commute_on (F : Chain V →ₗ[ℝ] Chain W) (c : Chain V)
    (h : ∀ S, c S ≠ 0 → boundary (F (face S)) = F (boundary (face S))) :
    boundary (F c) = F (boundary c) :=
  map_eq_on (boundary.comp F) (F.comp boundary) c h

omit [Fintype V] in
private theorem simplex_mem (S : Finset V) :
    face S ∈ chains ⊥ (↑S : Set V) S.card :=
  face_mem (by simp [Indep]) (Set.Subset.refl _)

private theorem subfaces {S T : Finset V} (h : boundary (face S) T ≠ 0) :
    T.card + 1 = S.card ∧ T ⊆ S := by
  simp only [boundary_apply, Chain, Finset.sum_apply] at h
  obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hm, hs⟩ := down_support hu
  have : S = insert u T := by simpa [face] using hs
  subst S
  exact ⟨(card_insert_of_notMem hm).symm, subset_insert _ _⟩

/-- A chain map on the full simplex on U, with specified carriers for the images.
    Only faces inside U are constrained. -/
private structure Carried (U : Set V) (G : SimpleGraph W) (A : Finset V → Set W)
    (F : Chain V →ₗ[ℝ] Chain W) : Prop where
  empty : F (face ∅) = face ∅
  mem : ∀ S : Finset V, (↑S : Set V) ⊆ U → F (face S) ∈ chains G (A S) S.card
  comm : ∀ S : Finset V, (↑S : Set V) ⊆ U → boundary (F (face S)) = F (boundary (face S))

private theorem build_map (hmono : Monotone A)
    (fill : ∀ (S : Finset V), (↑S : Set V) ⊆ U → ∀ n, S.card = n+1 →
      ∀ z ∈ chains G (A S) n, boundary z = 0 →
        ∃ y ∈ chains G (A S) (n+1), boundary y = z) :
    ∃ F, Carried U G A F := by
  classical
  suffices aux : ∀ n : ℕ, ∃ F : Chain V →ₗ[ℝ] Chain W, F (face ∅) = face ∅ ∧
      ∀ S : Finset V, (↑S : Set V) ⊆ U → S.card ≤ n →
        F (face S) ∈ chains G (A S) S.card ∧ boundary (F (face S)) = F (boundary (face S)) by
    obtain ⟨F, h0, hF⟩ := aux (Fintype.card V)
    exact ⟨F, h0, fun S hs => (hF S hs S.card_le_univ).1,
      fun S hs => (hF S hs S.card_le_univ).2⟩
  intro n
  induction n with
  | zero =>
    refine ⟨extendFaces (fun _ => face ∅), extend_face _ _, fun S _ h => ?_⟩
    have : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    subst S
    rw [extend_face, boundary_empty, boundary_empty, map_zero]
    exact ⟨empty_mem, rfl⟩
  | succ n ih =>
    obtain ⟨F, h0, hF⟩ := ih
    have step : ∀ S : Finset V, ∃ y : Chain W, (S.card ≤ n → y = F (face S)) ∧
        ((↑S : Set V) ⊆ U → S.card ≤ n+1 →
          y ∈ chains G (A S) S.card ∧ boundary y = F (boundary (face S))) := by
      intro S
      by_cases hle : S.card ≤ n
      · exact ⟨F (face S), fun _ => rfl, fun h _ => hF S h hle⟩
      by_cases hg : (↑S : Set V) ⊆ U ∧ S.card ≤ n+1
      · have hs : S.card = n+1 := Nat.le_antisymm hg.2 (Nat.lt_of_not_ge hle)
        have hm : F (boundary (face S)) ∈ chains G (A S) n := by
          apply map_mem_on
          intro T ht
          obtain ⟨he, hsub⟩ := subfaces ht
          have he' := Nat.succ.inj (he.trans hs)
          have hT := (hF T ((coe_subset.mpr hsub).trans hg.1) he'.le).1
          rw [he'] at hT
          exact chains_mono le_rfl (hmono hsub) hT
        have hd : boundary (F (boundary (face S))) = 0 := by
          rw [commute_on, boundary_boundary, map_zero]
          intro T ht
          obtain ⟨he, hsub⟩ := subfaces ht
          exact (hF T ((coe_subset.mpr hsub).trans hg.1) (Nat.succ.inj (he.trans hs)).le).2
        obtain ⟨y, hy, he⟩ := fill S hg.1 n hs _ hm hd
        exact ⟨y, fun h => (hle h).elim, fun _ _ => ⟨hs.symm ▸ hy, he⟩⟩
      exact ⟨0, fun h => (hle h).elim, fun h h' => (hg ⟨h, h'⟩).elim⟩
    choose f hf hf' using step
    refine ⟨extendFaces f, ?_, fun S hs hle => ?_⟩
    · rw [extend_face, hf ∅ (by simp), h0]
    · obtain ⟨hm, hd⟩ := hf' S hs hle
      rw [extend_face, hd]
      refine ⟨hm, map_eq_on _ _ _ fun T ht => ?_⟩
      rw [extend_face, hf T (Nat.le_of_succ_le_succ ((subfaces ht).1.le.trans hle))]

private theorem simplex_map (hmono : Monotone A)
    (hne : ∀ S : Finset V, (↑S : Set V) ⊆ U → S.Nonempty → (A S).Nonempty) :
    ∃ F, Carried U ⊥ A F := by
  apply build_map hmono
  intro S hs n hn z hz hd
  obtain ⟨u, hu⟩ := hne S hs (card_pos.mp (by omega))
  exact cone_fill hu (by simp) hz hd

/-- A top-dimensional cycle in a nonempty simplex vanishes. -/
private theorem top_cycle {S : Finset V} (hne : S.Nonempty) {z : Chain V}
    (hm : z ∈ chains ⊥ (↑S : Set V) S.card) (hd : boundary z = 0) : z = 0 := by
  obtain ⟨u, hu⟩ := hne
  have h : up u z = 0 := by
    ext T
    by_contra ht
    obtain ⟨hT, h'⟩ := up_support (show up u z T ≠ 0 from ht)
    obtain ⟨he, _, hs⟩ := supported hm h'
    have e := eq_of_subset_of_card_le (coe_subset.mp hs) he.ge
    exact notMem_erase u T (e.symm ▸ hu)
  simpa [hd, h] using (boundary_up u z).symm

/-- If the two carriers send each face back inside itself, the composite
    fixes that face, including its orientation. -/
private theorem comp_face {U' : Set W} {B : Finset W → Set V}
    {F : Chain V →ₗ[ℝ] Chain W} {L : Chain W →ₗ[ℝ] Chain V}
    (hf : Carried U G A F) (hl : Carried U' ⊥ B L)
    (h : ∀ S : Finset V, (↑S : Set V) ⊆ U → ∀ T : Finset W, (↑T : Set W) ⊆ A S →
      (↑T : Set W) ⊆ U' ∧ B T ⊆ (↑S : Set V))
    (S : Finset V) (hs : (↑S : Set V) ⊆ U) : L (F (face S)) = face S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rw [hf.empty, hl.empty]
    have hm := hf.mem S hs
    have hm' : L (F (face S)) ∈ chains ⊥ (↑S : Set V) S.card := by
      apply map_mem_on
      intro T ht
      obtain ⟨he, _, hT⟩ := supported hm ht
      obtain ⟨h1, h2⟩ := h S hs T hT
      rw [← he]
      exact chains_mono le_rfl h2 (hl.mem T h1)
    apply sub_eq_zero.mp
    apply top_cycle hne ((chains _ _ _).sub_mem hm' (simplex_mem S))
    rw [map_sub, sub_eq_zero, commute_on L _ (fun T ht =>
      hl.comm T (h S hs T (supported hm ht).2.2).1), hf.comm S hs]
    refine map_eq_on (L.comp F) LinearMap.id _ fun T ht => ?_
    obtain ⟨he, hT⟩ := subfaces ht
    exact ih T ⟨hT, fun ht => by have := card_le_card ht; omega⟩ ((coe_subset.mpr hT).trans hs)

/-- Fill in the original coordinates using the connectivity of an induced graph.
    The two maps account for the independent choice of orientations on the subtype. -/
theorem fill_induce (H : SimpleGraph V) (U : Set V) [Fintype U]
    (hj : (j : WithTop ℕ) < eta (H.induce U)) {z : Chain V}
    (hz : z ∈ chains H U j) (hd : boundary z = 0) :
    ∃ y ∈ chains H U (j+1), boundary y = z := by
  let A : Finset V → Set U := fun S => {w | w.val ∈ S}
  let B : Finset U → Set V := fun T => Subtype.val '' (↑T : Set U)
  obtain ⟨F, hf⟩ := simplex_map (U := U) (A := A) (fun _ _ h _ hw => h hw)
    (fun _ h ⟨v, hv⟩ => ⟨⟨v, h hv⟩, hv⟩)
  obtain ⟨L, hl⟩ := simplex_map (U := Set.univ) (A := B)
    (fun _ _ h => Set.image_mono (coe_subset.mpr h))
    (fun _ _ ⟨v, hv⟩ => ⟨v.val, v, hv, rfl⟩)
  have hF : F z ∈ chains (H.induce U) Set.univ j := by
    apply map_mem_on
    intro S hs T ht
    obtain ⟨he, hi, hsub⟩ := supported hz hs
    obtain ⟨he', _, hT⟩ := supported (hf.mem S hsub) ht
    exact ⟨he'.trans he, fun a ha b hb => hi a.val (hT ha) b.val (hT hb), Set.subset_univ _⟩
  have hD : boundary (F z) = 0 := by
    rw [commute_on F z fun S hs => hf.comm S (supported hz hs).2.2, hd, map_zero]
  obtain ⟨y, hy, hy'⟩ := fill_of_lt_eta hj hF hD
  refine ⟨L y, ?_, ?_⟩
  · apply map_mem_on
    intro T ht S hs
    obtain ⟨he, hi, _⟩ := supported hy ht
    obtain ⟨he', _, hS⟩ := supported (hl.mem T (Set.subset_univ _)) hs
    refine ⟨he'.trans he, ?_, ?_⟩
    · intro a ha b hb
      obtain ⟨a', ha', rfl⟩ := hS ha
      obtain ⟨b', hb', rfl⟩ := hS hb
      exact hi a' ha' b' hb'
    · intro v hv
      obtain ⟨v', _, rfl⟩ := hS hv
      exact v'.property
  · rw [commute_on L y fun T _ => hl.comm T (Set.subset_univ _), hy']
    refine map_eq_on (L.comp F) LinearMap.id z fun S hs =>
      comp_face hf hl ?_ S (supported hz hs).2.2
    intro R _ T ht
    refine ⟨Set.subset_univ _, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact ht ha

/-- Transport a finite connectivity bound across a relabelling of vertices.
    In particular an induced graph of survivors can be indexed by a flat subtype. -/
theorem eta_relabel (H : SimpleGraph V) (G : SimpleGraph W) (e : V ≃ W)
    (he : ∀ u v, G.Adj (e u) (e v) ↔ H.Adj u v) : eta G ≤ eta H := by
  by_contra! h
  obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
  obtain ⟨z, hz, hd, hn⟩ := nonvanishing_of_eta hj.symm
  let A : Finset V → Set W := fun S => {w | e.symm w ∈ S}
  let B : Finset W → Set V := fun T => {v | e v ∈ T}
  obtain ⟨F, hf⟩ := simplex_map (U := Set.univ) (A := A) (fun _ _ h _ hw => h hw)
    (fun _ _ ⟨v, hv⟩ => ⟨e v, by simpa [A]⟩)
  obtain ⟨L, hl⟩ := simplex_map (U := Set.univ) (A := B) (fun _ _ h _ hv => h hv)
    (fun _ _ ⟨w, hw⟩ => ⟨e.symm w, by simpa [B]⟩)
  have hF : F z ∈ chains G Set.univ j := by
    apply map_mem_on
    intro S hs T ht
    obtain ⟨hc, hi, hsub⟩ := supported hz hs
    obtain ⟨hc', _, hT⟩ := supported (hf.mem S hsub) ht
    refine ⟨hc'.trans hc, fun a ha b hb hab => hi _ (hT ha) _ (hT hb) ?_, Set.subset_univ _⟩
    exact (he _ _).mp (by simpa using hab)
  have hD : boundary (F z) = 0 := by
    rw [commute_on F z fun S _ => hf.comm S (Set.subset_univ _), hd, map_zero]
  obtain ⟨y, hy, hy'⟩ := fill_of_lt_eta (hj.trans_lt h) hF hD
  apply hn
  refine ⟨L y, ?_, ?_⟩
  · apply map_mem_on
    intro T ht S hs
    obtain ⟨hc, hi, _⟩ := supported hy ht
    obtain ⟨hc', _, hS⟩ := supported (hl.mem T (Set.subset_univ _)) hs
    exact ⟨hc'.trans hc, fun a ha b hb hab => hi _ (hS ha) _ (hS hb) ((he a b).mpr hab),
      Set.subset_univ _⟩
  · rw [commute_on L y fun T _ => hl.comm T (Set.subset_univ _), hy']
    refine map_eq_on (L.comp F) LinearMap.id _ fun S _ =>
      comp_face hf hl ?_ S (Set.subset_univ _)
    intro R _ T ht
    refine ⟨Set.subset_univ _, fun v hv => ?_⟩
    simpa [A] using ht (show e v ∈ T from hv)

end Simplicial

/-- The homological independent-transversal criterion, including empty parts. -/
theorem independent_transversal_of_eta {P : Type*} [Fintype P] [DecidableEq P]
    (H : SimpleGraph V) (part : V → P)
    (h : ∀ Q : Finset P, (Q.card : WithTop ℕ) ≤ eta (H.induce {v | part v ∈ Q})) :
    HasIndependentTransversal H part := by
  let A : Finset P → Set V := fun Q => {v | part v ∈ Q}
  let B : Finset V → Set P := fun S => part '' (↑S : Set V)
  have hex : ∃ F, Carried Set.univ H A F := by
    apply build_map (A := A) (fun _ _ h _ hv => h hv)
    intro Q _ n hn z hz hd
    apply fill_induce H {v | part v ∈ Q} _ hz hd
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (show n < Q.card by omega)) (h Q)
  obtain ⟨F, hf⟩ := hex
  obtain ⟨L, hl⟩ := simplex_map (U := Set.univ) (A := B)
    (fun _ _ ht => Set.image_mono (coe_subset.mpr ht))
    (fun _ _ ⟨v, hv⟩ => ⟨part v, v, hv, rfl⟩)
  have he : L (F (face univ)) = face univ := by
    refine comp_face hf hl ?_ _ (Set.subset_univ _)
    intro Q _ T ht
    refine ⟨Set.subset_univ _, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ht hv
  have hne : L (F (face univ)) univ ≠ 0 := by rw [he, face_self]; exact one_ne_zero
  rw [map_on_faces L] at hne
  simp only [Chain, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hne
  obtain ⟨S, _, hs⟩ := exists_ne_zero_of_sum_ne_zero hne
  have hi := (supported (hf.mem univ (Set.subset_univ _)) (left_ne_zero_of_mul hs)).2.1
  have hb := (supported (hl.mem S (Set.subset_univ _)) (right_ne_zero_of_mul hs)).2.2
  have hall : ∀ p, ∃ v ∈ S, part v = p := fun p => hb (mem_univ p)
  choose f hfS hfp using hall
  exact ⟨f, hfp, fun p q _ => hi _ (hfS p) _ (hfS q)⟩

namespace Simplicial

/-! Collect the new faces in a filling after deleting the edge uv by
    extracting both endpoints. Two extractions commute with the boundary. -/

theorem double_boundary (u v : V) (c : Chain V) :
    boundary (down v (down u c)) = down v (down u (boundary c)) := by
  rw [down_boundary u, map_neg, down_boundary, neg_neg]

theorem double_zero {u v : V} (e : H.Adj u v) {z : Chain V}
    (hz : z ∈ chains H Set.univ j) : down v (down u z) = 0 := by
  ext S
  by_contra h
  have h' := (down_support (show down v (down u z) S ≠ 0 from h)).2
  have hi := (supported hz (down_support h').2).2.1
  exact hi _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _)) e

private theorem down_up_cancel (u : V) {c : Chain V}
    (h : ∀ S, c S ≠ 0 → u ∉ S) : down u (up u c) = c := by
  have hu : up u (down u c) = 0 := by
    ext S
    rw [up_down, Pi.zero_apply]
    split
    · exact by_contra fun hc => h S hc ‹u ∈ S›
    · rfl
  simpa [hu] using anticomm_up u u c

omit [Fintype V] [DecidableEq V] in
private theorem old_indep {u v : V} {S : Finset V} (hi : Indep (deleteEdge H u v) S)
    (h : u ∈ S → v ∈ S → False) : Indep H S := by
  intro a ha b hb e
  apply hi a ha b hb
  rw [deleteEdge_adj]
  refine ⟨e, ?_⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact h ha hb
  · exact h hb ha

private theorem old_chains {u v : V} (e : H.Adj u v) {y : Chain V}
    (hy : y ∈ chains (deleteEdge H u v) Set.univ j)
    (hzero : down v (down u y) = 0) : y ∈ chains H Set.univ j := by
  intro S hs
  obtain ⟨he, hi, ht⟩ := supported hy hs
  refine ⟨he, old_indep hi ?_, ht⟩
  intro hu hv
  have h' : up v (down v (down u y)) (S.erase u) = 0 := by simp [hzero]
  rw [up_down, ite_eq_left (mem_erase.mpr ⟨e.ne.symm, hv⟩), down_apply,
    ite_eq_right (notMem_erase _ _), insert_erase hu] at h'
  exact (mul_ne_zero (sign_ne _ _) hs) h'

private theorem double_mem {u v : V} {y : Chain V}
    (hy : y ∈ chains (deleteEdge H u v) Set.univ (j+1+1)) :
    down v (down u y) ∈ chains H (survivors H u v) j := by
  intro S hs
  obtain ⟨hv, h1⟩ := down_support hs
  obtain ⟨hu, h2⟩ := down_support h1
  have hu' : u ∉ S := fun m => hu (mem_insert_of_mem m)
  obtain ⟨he, hi, _⟩ := supported (down_mem v (down_mem u hy)) hs
  have hi' := (supported hy h2).2.1
  refine ⟨he, old_indep hi (fun m => (hu' m).elim), ?_⟩
  intro w hw
  have hwu : w ≠ u := fun e => hu' (e ▸ hw)
  have hwv : w ≠ v := fun e => hv (e ▸ hw)
  have hw' : w ∈ insert u (insert v S) := mem_insert_of_mem (mem_insert_of_mem hw)
  refine ⟨hwu, hwv, fun e => ?_, fun e => ?_⟩
  · exact hi' u (mem_insert_self _ _) w hw' ((deleteEdge_adj H).mpr ⟨e, by simp [hwv, hwu]⟩)
  · exact hi' v (mem_insert_of_mem (mem_insert_self _ _)) w hw'
      ((deleteEdge_adj H).mpr ⟨e, by simp [hwv, hwu]⟩)

private theorem double_lift {u v : V} (e : H.Adj u v) {c : Chain V}
    (hc : c ∈ chains H (survivors H u v) j) :
    ∃ w ∈ chains (deleteEdge H u v) Set.univ (j+1+1), down v (down u w) = c := by
  let A := insert u (insert v (survivors H u v))
  have hsub : survivors H u v ⊆ A := fun _ m => Or.inr (Or.inr m)
  have hc' : c ∈ chains (deleteEdge H u v) A j :=
    chains_mono (SimpleGraph.deleteEdges_le _) hsub hc
  have hu : ∀ w ∈ A, ¬(deleteEdge H u v).Adj u w := by
    rintro w (rfl | rfl | h)
    · exact (deleteEdge H _ _).loopless.irrefl _
    · simp
    · exact fun h' => h.2.2.1 ((deleteEdge_adj H).mp h').1
  have hv : ∀ w ∈ A, ¬(deleteEdge H u v).Adj v w := by
    rintro w (rfl | rfl | h)
    · simp
    · exact (deleteEdge H _ _).loopless.irrefl _
    · exact fun h' => h.2.2.2 ((deleteEdge_adj H).mp h').1
  refine ⟨up u (up v c), chains_mono le_rfl (Set.subset_univ A)
    (up_mem (Or.inl rfl) hu (up_mem (Or.inr (Or.inl rfl)) hv hc')), ?_⟩
  have hcu : ∀ S, up v c S ≠ 0 → u ∉ S := by
    intro S hs hm
    exact (supported hc (up_support hs).2).2.2 (mem_erase.mpr ⟨e.ne, hm⟩) |>.1 rfl
  rw [down_up_cancel u hcu, down_up_cancel v]
  exact fun S hs hm => ((supported hc hs).2.2 hm).2.1 rfl

end Simplicial

theorem eta_pos_of_vertex (H : SimpleGraph V) (u : V) : 0 < eta H := by
  by_contra! h
  have h0 : eta H = ↑(0 : ℕ) := le_antisymm h bot_le
  obtain ⟨z, hz, hd, hn⟩ := nonvanishing_of_eta h0
  have hz' : z ∈ chains H {u} 0 := by
    intro S hs
    obtain ⟨he, hi, _⟩ := supported hz hs
    exact ⟨he, hi, by simp [card_eq_zero.mp he]⟩
  obtain ⟨y, hy, he⟩ := cone_fill (Set.mem_singleton u) (by simp) hz' hd
  exact hn ⟨y, chains_mono le_rfl (Set.subset_univ _) hy, he⟩

/-- If deleting an edge raises connectivity, exploding it lowers connectivity. -/
theorem eta_del_or_explode (H : SimpleGraph V) (hfin : eta H < ⊤) {u v : V} (e : H.Adj u v) :
    eta (H.deleteEdges {s(u, v)}) ≤ eta H ∨ eta (explode H u v) + 1 ≤ eta H := by
  obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
  cases j with
  | zero => exact ((eta_pos_of_vertex H u).ne hj).elim
  | succ n =>
    obtain ⟨z, hz, hd, hn⟩ := nonvanishing_of_eta hj.symm
    rw [← hj]
    refine or_iff_not_imp_left.mpr fun hdel => ?_
    have hl : (↑(n+1 : ℕ) : WithTop ℕ) < eta (deleteEdge H u v) := lt_of_not_ge hdel
    obtain ⟨y, hy, he⟩ :=
      fill_of_lt_eta hl (chains_mono (SimpleGraph.deleteEdges_le _) (Set.Subset.refl _) hz) hd
    suffices eta (explode H u v) ≤ n by
      simpa using add_le_add_left this 1
    by_contra! hex
    have hb : boundary (down v (down u y)) = 0 := by
      rw [double_boundary, he, double_zero e hz]
    obtain ⟨c, hc, hc'⟩ := fill_induce H (survivors H u v) hex (double_mem hy) hb
    obtain ⟨w, hw, hw'⟩ := double_lift e hc
    apply hn
    refine ⟨y - boundary w, old_chains e ((chains _ _ _).sub_mem hy (boundary_mem hw)) ?_, ?_⟩
    · rw [map_sub, map_sub, ← double_boundary, hw', hc', sub_self]
    · rw [map_sub, boundary_boundary, sub_zero, he]

namespace Simplicial

/-! Weighted chains and harmonic representatives. The parameters a u are
the square roots of the vertex weights. -/

section Pairing

/-- The standard real inner product in the oriented face basis. -/
def pairing : Chain V →ₗ[ℝ] Chain V →ₗ[ℝ] ℝ where
  toFun x := {
    toFun y := ∑ S, x S * y S
    map_add' := by intros; simp [mul_add, sum_add_distrib]
    map_smul' := by intros; simp [mul_sum, mul_left_comm] }
  map_add' := by intros; ext; simp [add_mul, sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_sum, mul_assoc]

theorem pairing_apply (x y : Chain V) : pairing x y = ∑ S, x S * y S := rfl

theorem pairing_comm (x y : Chain V) : pairing x y = pairing y x := by
  simp [pairing_apply, mul_comm]

@[simp] theorem pairing_face (x : Chain V) (S : Finset V) :
    pairing x (face S) = x S := by
  simp [pairing_apply, face, mul_ite]

def energy (x : Chain V) : ℝ := ∑ S, x S ^ 2

theorem pairing_self (x : Chain V) : pairing x x = energy x := by
  simp [pairing_apply, energy, sq]

omit [DecidableEq V] in
theorem energy_nonneg (x : Chain V) : 0 ≤ energy x :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq V] in
theorem energy_pos {x : Chain V} (hx : x ≠ 0) : 0 < energy x := by
  obtain ⟨S, hs⟩ := Function.ne_iff.mp hx
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨S, mem_univ _, sq_pos_of_ne_zero hs⟩

/-- Orthogonally project onto a subspace by solving the restricted pairing.
    Its map into the dual is injective by positivity, hence surjective. -/
private theorem projection (B : Submodule ℝ (Chain V)) (x : Chain V) :
    ∃ b ∈ B, ∀ y ∈ B, pairing (x - b) y = 0 := by
  let F : B →ₗ[ℝ] Module.Dual ℝ B := {
    toFun b := (pairing b.val).comp B.subtype
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro b hb
    have hz : pairing b.val b.val = 0 := DFunLike.congr_fun hb b
    rw [pairing_self] at hz
    apply Subtype.ext
    exact by_contra fun h => (energy_pos (x := b.val) h).ne hz.symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := F) Subspace.dual_finrank_eq.symm).mp hinj
  obtain ⟨b, hb⟩ := hsurj ((pairing x).comp B.subtype)
  refine ⟨b.val, b.property, fun y hy => ?_⟩
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  exact (DFunLike.congr_fun hb (⟨y, hy⟩ : B)).symm

end Pairing

theorem adjoint (u : V) (x y : Chain V) :
    pairing (down u x) y = pairing x (up u y) := by
  have hd (S : Finset V) :
      down u x S = if u ∉ S then sign u S * x (insert u S) else 0 := by
    rw [down_apply, ite_not]
  simp only [pairing_apply, hd, up_apply, ite_mul, mul_ite, zero_mul, mul_zero,
    ← sum_filter]
  refine sum_bij' (fun S _ => insert u S) (fun T _ => T.erase u)
    (by simp) (by simp) (fun S h => erase_insert (mem_filter.mp h).2)
    (fun T h => insert_erase (mem_filter.mp h).2) ?_
  intro S h
  rw [erase_insert (mem_filter.mp h).2]
  ring

/-- The adjoint of the weighted boundary on the full simplex. -/
def coboundary (a : V → ℝ) : Chain V →ₗ[ℝ] Chain V := ∑ u, a u • up u

theorem coboundary_apply (a : V → ℝ) (x : Chain V) :
    coboundary a x = ∑ u, a u • up u x := by
  simp [coboundary, LinearMap.sum_apply]

theorem weighted_adjoint (a : V → ℝ) (x y : Chain V) :
    pairing (weighted a x) y = pairing x (coboundary a y) := by
  rw [pairing_comm, weighted_apply, coboundary_apply, map_sum, map_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [map_smul, map_smul, pairing_comm y, adjoint]

theorem laplacian (a : V → ℝ) (x : Chain V) :
    weighted a (coboundary a x) + coboundary a (weighted a x) = (∑ u, a u ^ 2) • x := by
  simp only [coboundary_apply, map_sum, map_smul, ← sum_add_distrib, ← smul_add, weighted_up,
    smul_smul, sq, sum_smul]

theorem cycle_energy (a : V → ℝ) {g : Chain V} (hd : weighted a g = 0) :
    energy (coboundary a g) = (∑ u, a u ^ 2) * energy g := by
  have h := laplacian a g
  rw [hd, map_zero, add_zero] at h
  rw [← pairing_self, ← weighted_adjoint, h, pairing_comm, map_smul, pairing_self, smul_eq_mul]

/-- Diagonal change of basis on the augmented simplex. -/
def scale (a : V → ℝ) (x : Chain V) : Chain V := fun S => (∏ u ∈ S, a u) * x S

omit [Fintype V] [DecidableEq V] in
theorem scale_mem (a : V → ℝ) {x : Chain V} (hx : x ∈ chains H Set.univ j) :
    scale a x ∈ chains H Set.univ j :=
  fun _ h => supported hx (right_ne_zero_of_mul h)

theorem scale_weighted (a : V → ℝ) (x : Chain V) :
    scale a (weighted a x) = boundary (scale a x) := by
  ext S
  simp only [scale, weighted_apply, boundary_apply, Chain, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : u ∈ S
  · simp [down_apply, hu]
  rw [down_apply, down_apply, ite_eq_right hu, ite_eq_right hu, scale, prod_insert hu]
  ring

omit [Fintype V] [DecidableEq V] in
theorem scale_injective {a : V → ℝ} (ha : ∀ u, a u ≠ 0) : Function.Injective (scale a) := by
  intro x y he
  ext S
  exact mul_left_cancel₀ (prod_ne_zero_iff.mpr fun v _ => ha v) (congrFun he S)

omit [Fintype V] [DecidableEq V] in
theorem scale_inv {a : V → ℝ} (ha : ∀ u, a u ≠ 0) (x : Chain V) :
    scale a (scale (fun u => (a u)⁻¹) x) = x := by
  ext S
  have hp : ∏ u ∈ S, a u ≠ 0 := prod_ne_zero_iff.mpr fun u _ => ha u
  simp [scale, prod_inv_distrib, hp]

private theorem weighted_class {a : V → ℝ} (ha : ∀ u, a u ≠ 0) (hj : Nonvanishing H j) :
    ∃ x ∈ chains H Set.univ j, weighted a x = 0 ∧
      x ∉ (chains H Set.univ (j+1)).map (weighted a) := by
  obtain ⟨z, hz, hd, hn⟩ := hj
  refine ⟨scale (fun u => (a u)⁻¹) z, scale_mem _ hz, ?_, ?_⟩
  · apply scale_injective ha
    rw [scale_weighted, scale_inv ha, hd]
    ext S
    simp [scale]
  · rintro ⟨y, hy, he⟩
    apply hn
    exact ⟨scale a y, scale_mem _ hy, by rw [← scale_weighted, he, scale_inv ha]⟩

/-- A harmonic representative, extended by zero to the full simplex.
    Its coboundary is supported entirely on nonindependent faces. -/
theorem harmonic {a : V → ℝ} (ha : ∀ u, a u ≠ 0) (hj : Nonvanishing H j) :
    ∃ g ∈ chains H Set.univ j, g ≠ 0 ∧ weighted a g = 0 ∧
      ∀ S, Indep H S → coboundary a g S = 0 := by
  obtain ⟨x, hx, hd, hn⟩ := weighted_class ha hj
  let B := (chains H Set.univ (j+1)).map (weighted a)
  obtain ⟨b, hb, hperp⟩ := projection B x
  have hbm : b ∈ chains H Set.univ j := by
    obtain ⟨y, hy, rfl⟩ := hb
    rw [weighted_apply]
    exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (down_mem u hy)
  have hbd : weighted a b = 0 := by
    obtain ⟨y, _, rfl⟩ := hb
    apply scale_injective ha
    rw [scale_weighted, scale_weighted, boundary_boundary]
    ext S
    simp [scale]
  have hg := (chains H Set.univ j).sub_mem hx hbm
  refine ⟨x - b, hg, fun he => hn (sub_eq_zero.mp he ▸ hb), by rw [map_sub, hd, hbd, sub_zero], ?_⟩
  intro S hi
  by_contra h
  have hc : coboundary a (x-b) ∈ chains ⊥ Set.univ (j+1) := by
    rw [coboundary_apply]
    apply Submodule.sum_mem
    intro u _
    exact Submodule.smul_mem _ _ (up_mem (Set.mem_univ u) (by simp)
      (chains_mono bot_le (Set.Subset.refl _) hg))
  have hm : face S ∈ chains H Set.univ (j+1) := by
    rw [← (supported hc h).1]
    exact face_mem hi (Set.subset_univ _)
  apply h
  rw [← pairing_face (coboundary a (x-b)) S, pairing_comm, ← weighted_adjoint, pairing_comm]
  exact hperp _ ⟨face S, hm, rfl⟩

/-! Counting the faces of the full coboundary along ordered edges. -/

theorem down_coboundary (u : V) (a : V → ℝ) (g : Chain V) :
    down u (coboundary a g) + coboundary a (down u g) = a u • g := by
  simp only [coboundary_apply, map_sum, map_smul, ← sum_add_distrib, ← smul_add, anticomm_up,
    smul_ite, smul_zero, sum_ite_eq, mem_univ, ite_true]

theorem double_edge (a : V → ℝ) {u v : V} (e : H.Adj u v)
    {g : Chain V} (hg : g ∈ chains H Set.univ j) :
    down v (down u (coboundary a g)) = a u • down v g - a v • down u g := by
  rw [eq_sub_of_add_eq (down_coboundary u a g), map_sub, map_smul,
    eq_sub_of_add_eq (down_coboundary v a (down u g)), double_zero e hg, map_zero, sub_zero]

theorem energy_down (u : V) (x : Chain V) :
    energy (down u x) = ∑ S, if u ∈ S then x S ^ 2 else 0 := by
  rw [← pairing_self, adjoint, pairing_apply]
  simp [mul_ite, sq]

theorem energy_count {g : Chain V} (hg : g ∈ chains H Set.univ j) :
    ∑ u, energy (down u g) = (j : ℝ) * energy g := by
  simp only [energy_down]
  rw [energy, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : g S = 0
  · simp [h]
  rw [← sum_filter]
  simp [(supported hg h).1]

theorem energy_double {u v : V} (hne : u ≠ v) (x : Chain V) :
    energy (down v (down u x)) = ∑ S, if u ∈ S ∧ v ∈ S then x S ^ 2 else 0 := by
  rw [← pairing_self, adjoint, adjoint, pairing_apply]
  refine sum_congr rfl fun S _ => ?_
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · rw [up_apply, ite_eq_left hu, up_down, ite_eq_left (mem_erase.mpr ⟨hne.symm, hv⟩),
        down_apply, ite_eq_right (notMem_erase _ _), insert_erase hu, ← mul_assoc (sign u _),
        sign_mul, one_mul, ite_eq_left ⟨hu, hv⟩, sq]
    · simp [up_apply, hv]
  · simp [up_apply, hu]

/-- Every nonzero face of the coboundary contains an edge and is thus
    counted at least twice, once in each direction. -/
theorem edge_bound (K : V → V → ℝ) (a : V → ℝ)
    (hk : ∀ u v, 0 ≤ K u v) (he : ∀ u v, H.Adj u v → 1 ≤ K u v)
    {g : Chain V} (hg : g ∈ chains H Set.univ j)
    (hc : ∀ S, Indep H S → coboundary a g S = 0) :
    2 * energy (coboundary a g) ≤
      ∑ u, ∑ v, K u v * energy (a u • down v g - a v • down u g) := by
  classical
  let x := coboundary a g
  let w := fun (S : Finset V) u v =>
    if H.Adj u v ∧ u ∈ S ∧ v ∈ S then (x S)^2 else 0
  have hw (S : Finset V) (u v : V) : 0 ≤ w S u v := by
    unfold w
    split
    · exact sq_nonneg _
    · exact le_rfl
  calc
    2 * energy x ≤ ∑ S, ∑ u, ∑ v, w S u v := by
      rw [energy, mul_sum]
      refine sum_le_sum fun S _ => ?_
      have hr (u : V) : 0 ≤ ∑ v, w S u v := sum_nonneg fun _ _ => hw _ _ _
      by_cases hs : x S = 0
      · rw [hs, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
        exact sum_nonneg fun _ _ => hr _
      have hi : ¬Indep H S := fun h => hs (hc S h)
      unfold Indep at hi
      push Not at hi
      obtain ⟨u, hu, v, hv, e⟩ := hi
      have row {b c : V} (hb : b ∈ S) (hc' : c ∈ S) (hbc : H.Adj b c) :
          x S ^ 2 ≤ ∑ t, w S b t := by
        have := single_le_sum (f := w S b) (fun t _ => hw S b t) (mem_univ c)
        simpa [w, hbc, hb, hc'] using this
      calc
        2 * x S ^ 2 = x S ^ 2 + x S ^ 2 := two_mul _
        _ ≤ ∑ b ∈ ({u, v} : Finset V), ∑ t, w S b t := by
          rw [sum_pair e.ne]
          exact add_le_add (row hu hv e) (row hv hu e.symm)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _ => hr b)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun u _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      by_cases e : H.Adj u v
      · rw [← double_edge a e hg]
        apply le_trans _ (le_mul_of_one_le_left (energy_nonneg _) (he u v e))
        rw [energy_double e.ne]
        simp [w, e, x]
      · simp only [w, e, false_and, ite_false, sum_const_zero]
        exact mul_nonneg (hk u v) (energy_nonneg _)

end Simplicial

variable {E : Type*} [Fintype E]

/-- Gram kernel of the vertex features. -/
def gram (s : V → E → ℝ) (u v : V) : ℝ := ∑ e, s u e * s v e

namespace Simplicial

section Gram

omit [DecidableEq V]

private theorem rotate_sum {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f : X → Y → Z → ℝ) :
    (∑ u, ∑ v, ∑ e, f u v e) = ∑ e, ∑ u, ∑ v, f u v e := by
  symm
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem gram_nonneg (s : V → E → ℝ) (b : V → ℝ) :
    0 ≤ ∑ u, ∑ v, gram s u v * (b u * b v) := by
  simp only [gram, sum_mul]
  rw [rotate_sum]
  refine sum_nonneg fun e _ => ?_
  have he : (∑ u, ∑ v, s u e * s v e * (b u * b v)) = (∑ u, s u e * b u) ^ 2 := by
    rw [sq, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by ring
  rw [he]
  exact sq_nonneg _

/-- Expand the ordered-pair squares. The cross term is minus twice
    a positive semidefinite quadratic form. -/
private theorem gram_squares (s : V → E → ℝ) (a x : V → ℝ) (M : ℝ)
    (hm : ∀ u, ∑ v, gram s u v * a v ^ 2 ≤ M) :
    (∑ u, ∑ v, gram s u v * (a u * x v - a v * x u) ^ 2) ≤ 2 * M * ∑ u, x u ^ 2 := by
  let D := fun u v => gram s u v * a v ^ 2 * x u ^ 2
  let b := fun u => a u * x u
  have hd : (∑ u, ∑ v, D u v) ≤ M * ∑ u, x u ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    unfold D
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hm u) (sq_nonneg _)
  have hflip : (∑ u, ∑ v, D v u) = ∑ u, ∑ v, D u v := sum_comm
  have hsym (u v : V) : gram s v u = gram s u v := by simp [gram, mul_comm]
  calc
    _ = ∑ u, ∑ v, (D u v + D v u - 2 * (gram s u v * (b u * b v))) := by
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      unfold D b
      rw [hsym u v]
      ring
    _ ≤ _ := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hflip]
      linarith only [hd, gram_nonneg s b]

private theorem gram_energy (s : V → E → ℝ) (a : V → ℝ) (x : V → Chain V) (M : ℝ)
    (hm : ∀ u, ∑ v, gram s u v * a v ^ 2 ≤ M) :
    (∑ u, ∑ v, gram s u v * energy (a u • x v - a v • x u)) ≤
      2 * M * ∑ u, energy (x u) := by
  simp only [energy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [rotate_sum]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun S _ => ?_
  simpa only [mul_sum] using gram_squares s a (fun u => x u S) M hm

end Gram

/-- The spectral inequality before normalizing the weighted row sums. -/
theorem positive_bound (s : V → E → ℝ) (p : V → ℝ) (M : ℝ)
    (hk : ∀ u v, 0 ≤ gram s u v) (he : ∀ u v, H.Adj u v → 1 ≤ gram s u v)
    (hp : ∀ v, 0 < p v) (hm : ∀ u, ∑ v, gram s u v * p v ≤ M)
    (hj : Nonvanishing H j) : ∑ v, p v ≤ j * M := by
  let a := fun v => Real.sqrt (p v)
  have ha (v : V) : a v ≠ 0 := (Real.sqrt_pos_of_pos (hp v)).ne'
  have ha2 (v : V) : a v ^ 2 = p v := Real.sq_sqrt (hp v).le
  obtain ⟨g, hg, hg0, hd, hc⟩ := harmonic ha hj
  have h := (edge_bound (gram s) a hk he hg hc).trans
    (gram_energy s a (fun u => down u g) M (by simpa only [ha2] using hm))
  rw [cycle_energy a hd, energy_count hg] at h
  simp only [ha2] at h
  apply le_of_mul_le_mul_right _ (energy_pos hg0)
  linarith only [h]

end Simplicial

/-- Aharoni–Berger–Meshulam bound. For a prescribed error ε, perturb every
    weight by δ so that the increase in the spectral upper bound is at most ε. -/
theorem abm_spectral_bound (H : SimpleGraph V) (s : V → E → ℝ) (p : V → ℝ)
    (hk : ∀ u v, 0 ≤ gram s u v)
    (he : ∀ u v, H.Adj u v → 1 ≤ gram s u v)
    (hp : ∀ v, 0 ≤ p v)
    (hm : ∀ u, ∑ v, gram s u v * p v ≤ 1)
    (hj : eta H = (j : WithTop ℕ)) : ∑ v, p v ≤ (j : ℝ) := by
  let C := ∑ u, ∑ v, gram s u v
  have hrow (u : V) : 0 ≤ ∑ v, gram s u v := sum_nonneg fun v _ => hk u v
  have hC : 0 ≤ C := sum_nonneg fun u _ => hrow u
  have hpos : 0 < (j : ℝ) * C + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg j) hC) one_pos
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / ((j : ℝ) * C + 1)
  have hδ : 0 < δ := div_pos hε hpos
  have hpert (u : V) : (∑ v, gram s u v * (p v + δ)) ≤ 1 + C * δ := by
    simp only [mul_add, sum_add_distrib, ← sum_mul]
    exact add_le_add (hm u) (mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun w => ∑ v, gram s w v) (fun w _ => hrow w) (mem_univ u)) hδ.le)
  calc
    ∑ v, p v ≤ ∑ v, (p v + δ) := sum_le_sum fun _ _ => le_add_of_nonneg_right hδ.le
    _ ≤ (j : ℝ) * (1 + C * δ) :=
      positive_bound s (fun v => p v + δ) _ hk he
        (fun v => add_pos_of_nonneg_of_pos (hp v) hδ) hpert (nonvanishing_of_eta hj)
    _ ≤ (j : ℝ) + ε := by
      have h : δ * ((j : ℝ) * C + 1) = ε := div_mul_cancel₀ _ hpos.ne'
      linarith only [hδ, h]

theorem abm_spectral_bound_of_ne_top (H : SimpleGraph V) (s : V → E → ℝ) (p : V → ℝ)
    (hk : ∀ u v, 0 ≤ gram s u v)
    (he : ∀ u v, H.Adj u v → 1 ≤ gram s u v)
    (hp : ∀ v, 0 ≤ p v)
    (hm : ∀ u, ∑ v, gram s u v * p v ≤ 1)
    (h : eta H ≠ ⊤) : ∑ v, p v ≤ ((eta H).untop h : ℝ) :=
  abm_spectral_bound H s p hk he hp hm (WithTop.coe_untop _ h).symm

end SantaClausGap

