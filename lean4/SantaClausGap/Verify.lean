module

public import SantaClausGap.MainTheorem

/-! Check the full polymorphic types, then inspect their dependencies. -/

@[expose] public section

namespace SantaClausGap

example : ∀ {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
    (inst : Instance P I) (T : ℝ), CLPFeasible inst T →
      HasAllocation inst (T / (3 + (5 * Real.sqrt 205 - 41) / 246)) :=
  @santa_claus_clp_gap_radical

example : ∀ {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
    (inst : Instance P I) (T : ℝ), CLPFeasible inst T →
      HasAllocation inst (T / (3124346 / 1000000 : ℝ)) :=
  @santa_claus_clp_gap_decimal

example : ∀ {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
    (inst : Instance P I) (T : ℝ), CLPFeasible inst T →
      HasAllocation inst ((8 / 25 : ℝ) * T) :=
  @santa_claus_clp_gap_25_8

example : ∀ {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
    (inst : Instance P I) (T : ℝ), CLPFeasible inst T →
      HasAllocation inst ((102 / 319 : ℝ) * T) :=
  @santa_claus_clp_gap_319_102

example :
    (3124345956570 : ℝ) / 10 ^ 12 < 3 + (5 * Real.sqrt 205 - 41) / 246 ∧
      3 + (5 * Real.sqrt 205 - 41) / 246 < (3124345956571 : ℝ) / 10 ^ 12 :=
  santa_claus_clp_gap_R_bounds

#print axioms santa_claus_clp_gap_radical
#print axioms santa_claus_clp_gap_decimal
#print axioms santa_claus_clp_gap_25_8
#print axioms santa_claus_clp_gap_319_102
#print axioms santa_claus_clp_gap_R_bounds

end SantaClausGap
