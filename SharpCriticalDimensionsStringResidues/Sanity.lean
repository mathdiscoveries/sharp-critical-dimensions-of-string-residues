/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import SharpCriticalDimensionsStringResidues.Main

/-!
# Witnesses and tests

The first part gives, for each compared theorem with hypotheses, objects that satisfy them. The
second part tests each definition: one statement that holds and one that fails.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues.Sanity

open SharpCriticalDimensionsStringResidues Polynomial

/-! ## 1. Witnesses for the hypotheses -/

theorem gegenbauer_generating_function_nonvacuous :
    ∃ (lam : ℝ) (_ : 0 < lam) (x : ℝ) (_ : |x| ≤ 1) (z : ℝ) (_ : |z| < 1), True :=
  ⟨1, by norm_num, 1 / 2, by norm_num [abs_of_pos], 1 / 3, by norm_num [abs_of_pos], trivial⟩

theorem gegenbauer_expansion_nonvacuous :
    ∃ (lam : ℝ) (_ : 0 < lam) (_ : ℝ[X]), True :=
  ⟨7 / 2, by norm_num, X ^ 2, trivial⟩

theorem lowest_allowed_index_nonvacuous : ∃ (_ : Family) (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨.R, 4, by norm_num, trivial⟩

theorem critical_dimension_expansion_nonvacuous : ∃ (_ : Family), True := ⟨.S, trivial⟩

theorem last_exceptional_level_nonvacuous : ∃ (_ : Family), True := ⟨.R, trivial⟩

theorem finitely_many_failures_nonvacuous : ∃ (_ : Family) (D : ℝ) (_ : 3 < D), True :=
  ⟨.P, 11, by norm_num, trivial⟩

theorem small_levels_nonvacuous :
    ∃ (f : Family) (n : ℕ) (_ : 3 ≤ n) (_ : n ≤ 20 ∨ (f = .P ∧ n ≤ 40)), True :=
  ⟨.P, 30, by norm_num, Or.inr ⟨rfl, by norm_num⟩, trivial⟩

/-! ## 2. Tests of the definitions -/

theorem gegenbauer_holds : gegenbauer 1 2 = 4 * X ^ 2 - 1 := by
  refine Polynomial.funext fun x => ?_
  simp [gegenbauer]; ring

theorem gegenbauer_fails : gegenbauer 1 1 ≠ X := by
  intro h
  have := congrArg (eval 1) h
  norm_num [gegenbauer] at this

theorem gegenbauerSum_holds :
    gegenbauerSum 1 (Finsupp.single 1 3) = C 3 * gegenbauer 1 1 := by
  simp [gegenbauerSum]

theorem gegenbauerSum_fails : gegenbauerSum 1 (Finsupp.single 0 1) ≠ 0 := by
  simp [gegenbauerSum, gegenbauer]

theorem gegenbauerCoeff_holds : gegenbauerCoeff 1 (gegenbauer 1 2) 2 = 1 := by
  rw [gegenbauerCoeff_eq_repr 1 one_pos, ← gegenbauerBasis_apply 1 one_pos, Module.Basis.repr_self]
  simp

theorem gegenbauerCoeff_fails : gegenbauerCoeff 1 (gegenbauer 1 2) 0 ≠ 1 := by
  rw [gegenbauerCoeff_eq_repr 1 one_pos, ← gegenbauerBasis_apply 1 one_pos, Module.Basis.repr_self]
  simp

/-- In dimension 11 the spin-0 coefficient of `P_3` is negative. -/
theorem spinCoeff_holds : spinCoeff 11 (polyP 3) 0 = -(1 / 40) := by
  rw [spinCoeff_polyP_three_zero (by norm_num)]; norm_num

theorem spinCoeff_fails : ¬ 0 < spinCoeff 11 (polyP 3) 0 := by
  rw [spinCoeff_holds]; norm_num

theorem tVar_holds : tVar 2 = X - 1 := by simp [tVar]

theorem tVar_fails : tVar 2 ≠ X := by
  intro h
  have := congrArg (eval 0) h
  simp [tVar] at this

theorem uVar_holds : uVar 2 = -(X + 1) := by simp [uVar]

theorem uVar_fails : uVar 2 ≠ X := by
  intro h
  have := congrArg (eval 0) h
  simp [uVar] at this

theorem polyP_holds : polyP 3 = C (9 / 4) * X ^ 2 - C (1 / 4) := polyP_three

theorem polyP_fails : polyP 2 ≠ 1 := by
  rw [polyP_two]
  intro h
  have := congrArg (eval 0) h
  simp at this

theorem polyR_holds : polyR 1 = C (1 / 8) * (X ^ 2 + 15) := polyR_one

theorem polyR_fails : polyR 1 ≠ 1 := by
  rw [polyR_one]
  intro h
  have := congrArg (eval 0) h
  norm_num at this

theorem polyS_holds : polyS 1 = (X ^ 2 + 3) * (C (1 / 8) * (X ^ 2 + 15)) := polyS_one

theorem polyS_fails : polyS 1 ≠ polyR 1 := by
  rw [polyS_one, polyR_one]
  intro h
  have := congrArg (eval 0) h
  norm_num at this

theorem residuePoly_holds : residuePoly .P 2 = X := polyP_two

theorem residuePoly_fails : residuePoly .P 2 ≠ residuePoly .P 1 := by
  change polyP 2 ≠ polyP 1
  rw [polyP_one, polyP_two]
  intro h
  have := congrArg (eval 0) h
  simp at this

theorem rate_holds : rate .P = 1 := rfl

theorem rate_fails : rate .R ≠ 1 := by norm_num [rate]

theorem isAllowed_holds : IsAllowed .P 4 1 := by norm_num [IsAllowed]

theorem isAllowed_fails : ¬ IsAllowed .P 4 0 := by norm_num [IsAllowed]

theorem lowestIndex_holds : lowestIndex .P 4 = 1 := rfl

theorem lowestIndex_fails : lowestIndex .R 4 ≠ 1 := by norm_num [lowestIndex]

theorem isPositiveIn_holds : IsPositiveIn .P 3 9 :=
  (isPositiveIn_three_iff (by norm_num)).2 (by norm_num)

theorem isPositiveIn_fails : ¬ IsPositiveIn .P 3 10 := fun h =>
  absurd ((isPositiveIn_three_iff (by norm_num)).1 h) (lt_irrefl _)

theorem criticalDimension_holds : criticalDimension .P 3 = 10 := critical_dimension_three

theorem criticalDimension_fails : criticalDimension .P 3 ≠ ⊤ := by
  rw [critical_dimension_three]
  exact EReal.coe_ne_top 10

/-- `P_3` is not positive in dimension 11, so every level from which on `P_n` is positive there is at
least 4. -/
theorem positivityLevel_holds : 4 ≤ positivityLevel .P 11 := by
  refine le_iInf₂ fun N hN => ?_
  by_contra h
  have h3 : N ≤ 3 := by
    have : (N : ℕ∞) < (4 : ℕ) := not_le.1 h
    have := Nat.cast_lt.1 this
    omega
  have := (isPositiveIn_three_iff (D := 11) (by norm_num)).1 (hN.2 3 h3)
  norm_num at this

theorem positivityLevel_fails : positivityLevel .P 11 ≠ 1 := by
  intro h
  have h4 := positivityLevel_holds
  rw [h] at h4
  exact absurd h4 (by norm_num)

end SharpCriticalDimensionsStringResidues.Sanity
