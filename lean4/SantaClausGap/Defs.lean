module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Restricted allocation and the labelled graph of Section 2. -/

@[expose] public section

open Finset

namespace SantaClausGap

structure Instance (P I : Type*) [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I] where
  val : I → ℝ
  val_nonneg : ∀ i, 0 ≤ val i
  desires : P → Finset I

section Graph

variable {V P : Type*} (G : SimpleGraph V)

/-- The restriction to parts with labels in `Q`. -/
abbrev onParts [DecidableEq P] (part : V → P) (Q : Finset P) :=
  G.induce {v | part v ∈ Q}

abbrev deleteEdge (u v : V) := G.deleteEdges {s(u, v)}

theorem deleteEdge_adj {u v a b : V} :
    (deleteEdge G u v).Adj a b ↔ G.Adj a b ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
  simp only [deleteEdge, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]

def survivors (u v : V) : Set V :=
  {w | w ≠ u ∧ w ≠ v ∧ ¬G.Adj u w ∧ ¬G.Adj v w}

noncomputable instance [Fintype V] (u v : V) : Fintype (survivors G u v) :=
  Fintype.ofFinite _

/-- Delete the closed neighborhoods of both endpoints in the current graph. -/
def explode (u v : V) := G.induce (survivors G u v)

@[simp] theorem explode_adj {u v : V} {a b : survivors G u v} :
    (explode G u v).Adj a b ↔ G.Adj a b := Iff.rfl

def HasIndependentTransversal (part : V → P) : Prop :=
  ∃ f : P → V, (∀ p, part (f p) = p) ∧ ∀ p q, p ≠ q → ¬G.Adj (f p) (f q)

end Graph

section Allocation

variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
  (inst : Instance P I)

/-- We extend weights by zero outside each player's configurations. -/
def CLPFeasible (T : ℝ) : Prop :=
  ∃ x : P → Finset I → ℝ, (∀ p C, 0 ≤ x p C) ∧
    (∀ p C, x p C ≠ 0 → C ⊆ inst.desires p ∧ T ≤ ∑ i ∈ C, inst.val i) ∧
    (∀ p, 1 ≤ ∑ C, x p C) ∧
    ∀ i : I, (∑ p, ∑ C : Finset I with i ∈ C, x p C) ≤ 1

def HasAllocation (t : ℝ) : Prop :=
  ∃ S : P → Finset I, (∀ p, S p ⊆ inst.desires p) ∧
    (∀ p q, p ≠ q → Disjoint (S p) (S q)) ∧
    ∀ p, t ≤ ∑ i ∈ S p, inst.val i

/-- Use `t = 1` after scaling. -/
def MinimalBundle (t : ℝ) (p : P) (S : Finset I) : Prop :=
  S ⊆ inst.desires p ∧ t ≤ ∑ i ∈ S, inst.val i ∧
    ∀ A ⊂ S, (∑ i ∈ A, inst.val i) < t

variable (t : ℝ)

def Bundle := {b : P × Finset I // MinimalBundle inst t b.1 b.2}

noncomputable instance : Fintype (Bundle inst t) := by
  unfold Bundle
  exact Fintype.ofFinite _

instance : DecidableEq (Bundle inst t) := by unfold Bundle; infer_instance

variable {inst t} in
def Bundle.player (b : Bundle inst t) := b.val.1

variable {inst t} in
def Bundle.items (b : Bundle inst t) := b.val.2

variable {inst t} in
theorem Bundle.minimal (b : Bundle inst t) : MinimalBundle inst t b.player b.items :=
  b.property

def allocationGraph : SimpleGraph (Bundle inst t) where
  Adj a b := a.player ≠ b.player ∧ ¬Disjoint a.items b.items
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] theorem allocationGraph_adj {a b : Bundle inst t} :
    (allocationGraph inst t).Adj a b ↔ a.player ≠ b.player ∧ ¬Disjoint a.items b.items :=
  Iff.rfl

theorem hasAllocation_of_transversal
    (h : HasIndependentTransversal (allocationGraph inst t) Bundle.player) :
    HasAllocation inst t := by
  obtain ⟨f, hf, hg⟩ := h
  refine ⟨fun p => (f p).items, fun p => ?_, fun p q hpq => ?_, fun p => (f p).minimal.2.1⟩
  · simpa only [hf] using (f p).minimal.1
  · by_contra h'
    exact hg p q hpq ⟨by simpa [hf], h'⟩

end Allocation
end SantaClausGap
