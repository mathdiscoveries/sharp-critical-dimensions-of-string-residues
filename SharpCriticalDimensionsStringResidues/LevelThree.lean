/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.Expansion
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-!
# The superstring residue at levels 1, 2 and 3

`P_1 = 1` has the coefficient 1 at spin 0 in every dimension `D > 3`, and `P_2 = x`. `P_3 = (9 x² - 1) / 4` has the
allowed coefficients `b_0 = 9 / (4 (D - 1)) - 1 / 4` and `b_2 = 9 / (2 (D - 3) (D - 1))` for `D > 3`.
Hence the critical dimension of `P_3` is 10.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial

theorem polyP_one : polyP 1 = 1 := by simp [polyP]

theorem polyP_two : polyP 2 = X := by
  have h : Finset.Icc 1 (2 - 1) = {1} := rfl
  rw [polyP, h, Finset.prod_singleton]
  refine Polynomial.funext fun x => ?_
  simp [tVar]

theorem polyP_three : polyP 3 = C (9 / 4) * X ^ 2 - C (1 / 4) := by
  have h : Finset.Icc 1 (3 - 1) = {1, 2} := rfl
  rw [polyP, h, Finset.prod_pair (by norm_num)]
  refine Polynomial.funext fun x => ?_
  simp only [tVar, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one, eval_pow]
  push_cast
  ring

theorem spinCoeff_polyP_one {D : ℝ} (hD : 3 < D) : spinCoeff D (polyP 1) 0 = 1 := by
  have := spinCoeff_gegenbauer hD 0 0
  rwa [gegenbauer, ite_eq_left rfl, ← polyP_one] at this

theorem polyP_three_expansion {D : ℝ} (hD : 3 < D) :
    polyP 3 = C (9 / (4 * (D - 1)) - 1 / 4) * gegenbauer ((D - 3) / 2) 0
      + C (9 / (2 * (D - 3) * (D - 1))) * gegenbauer ((D - 3) / 2) 2 := by
  have h1 : D - 1 ≠ 0 := by linarith
  have h3 : D - 3 ≠ 0 := by linarith
  rw [polyP_three]
  refine Polynomial.funext fun x => ?_
  simp only [gegenbauer, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one, eval_pow]
  push_cast
  field_simp
  ring

theorem spinCoeff_polyP_three_zero {D : ℝ} (hD : 3 < D) :
    spinCoeff D (polyP 3) 0 = 9 / (4 * (D - 1)) - 1 / 4 := by
  rw [polyP_three_expansion hD, spinCoeff_add hD, spinCoeff_C_mul hD, spinCoeff_C_mul hD,
    spinCoeff_gegenbauer hD, spinCoeff_gegenbauer hD]
  norm_num

theorem spinCoeff_polyP_three_two {D : ℝ} (hD : 3 < D) :
    spinCoeff D (polyP 3) 2 = 9 / (2 * (D - 3) * (D - 1)) := by
  rw [polyP_three_expansion hD, spinCoeff_add hD, spinCoeff_C_mul hD, spinCoeff_C_mul hD,
    spinCoeff_gegenbauer hD, spinCoeff_gegenbauer hD]
  norm_num

theorem isPositiveIn_three_iff {D : ℝ} (hD : 3 < D) : IsPositiveIn .P 3 D ↔ D < 10 := by
  have h1 : 0 < D - 1 := by linarith
  have h3 : 0 < D - 3 := by linarith
  have e : 9 / (4 * (D - 1)) - 1 / 4 = (10 - D) / (4 * (D - 1)) := by field_simp; ring
  constructor
  · intro h
    have h0 : 0 < spinCoeff D (polyP 3) 0 := h 0 ⟨by norm_num, rfl⟩
    rw [spinCoeff_polyP_three_zero hD, e] at h0
    by_contra hc
    exact absurd h0 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  · intro h J hJ
    obtain ⟨hJ, hp⟩ : J ≤ 2 ∧ J % 2 = 0 := hJ
    change 0 < spinCoeff D (polyP 3) J
    interval_cases J
    · rw [spinCoeff_polyP_three_zero hD, e]
      exact div_pos (by linarith) (by linarith)
    · omega
    · rw [spinCoeff_polyP_three_two hD]
      positivity

/-- The critical dimension of `P_3` is 10. -/
theorem critical_dimension_three : criticalDimension .P 3 = 10 := by
  have h10 : ((10 : ℝ) : EReal) = 10 := by norm_cast
  rw [← h10]
  refine le_antisymm (iSup₂_le fun D hD => EReal.coe_le_coe_iff.2 ?_)
    (le_of_forall_lt fun c hc => ?_)
  · rcases hD with rfl | ⟨h3, h⟩
    · norm_num
    · exact ((isPositiveIn_three_iff h3).1 h).le
  · obtain ⟨q, hq, hq'⟩ := EReal.exists_between_coe_real hc
    have hq10 : q < 10 := EReal.coe_lt_coe_iff.1 hq'
    have h3 : 3 < max q 4 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    refine lt_of_lt_of_le hq (le_trans (EReal.coe_le_coe_iff.2 (le_max_left q 4)) ?_)
    exact le_iSup₂ (f := fun (D : ℝ) (_ : D = 3 ∨ (3 < D ∧ IsPositiveIn .P 3 D)) => (D : EReal))
      (max q 4) (Or.inr ⟨h3, (isPositiveIn_three_iff h3).2 (max_lt hq10 (by norm_num))⟩)

end SharpCriticalDimensionsStringResidues
