/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.GegenbauerODE
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coefficients as integrals

For `D ≥ 4` the coefficient of `C_J^{(lam)}`, `lam = (D - 3) / 2`, in a polynomial `f` is a positive
multiple of `∫_{-1}^1 f(x) C_J^{(lam)}(x) (1 - x²)^(lam - 1/2) dx`. This is the first statement of (F3) in the
written proof. The orthogonality behind it comes from the differential equation.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial MeasureTheory intervalIntegral

theorem one_sub_sq_nonneg {x : ℝ} (hx : x ∈ Set.uIcc (-1 : ℝ) 1) : 0 ≤ 1 - x ^ 2 := by
  rw [Set.uIcc_of_le (by norm_num)] at hx
  nlinarith [hx.1, hx.2]

theorem continuous_weight {a : ℝ} (ha : 0 ≤ a) : Continuous fun x : ℝ => (1 - x ^ 2) ^ a :=
  (continuous_const.sub (continuous_pow 2)).rpow_const fun _ => Or.inr ha

theorem gegenbauer_orthogonal {lam : ℝ} (h : 1 / 2 ≤ lam) {i j : ℕ} (hij : i ≠ j) :
    ∫ x in (-1 : ℝ)..1, (gegenbauer lam i).eval x * (gegenbauer lam j).eval x *
      (1 - x ^ 2) ^ (lam - 1 / 2) = 0 := by
  set y := gegenbauer lam i with hy
  set v := gegenbauer lam j with hv
  set W : ℝ → ℝ := fun x => (1 - x ^ 2) ^ (lam + 1 / 2) with hW
  have hcw := continuous_weight (show 0 ≤ lam - 1 / 2 by linarith)
  have hF : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt
      (fun x => W x * (y.eval x * (derivative v).eval x - (derivative y).eval x * v.eval x))
      (((i : ℝ) * (i + 2 * lam) - j * (j + 2 * lam)) *
        (y.eval x * v.eval x * (1 - x ^ 2) ^ (lam - 1 / 2))) x := by
    intro x hx
    have h0 := one_sub_sq_nonneg hx
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x := by
      simpa using ((hasDerivAt_id x).pow 2).const_sub 1
    have h2 : HasDerivAt W (-(2 * x) * (lam + 1 / 2) * (1 - x ^ 2) ^ (lam + 1 / 2 - 1)) x :=
      h1.rpow_const (Or.inr (by linarith))
    have h3 := ((y.hasDerivAt x).mul ((derivative v).hasDerivAt x)).sub
      (((derivative y).hasDerivAt x).mul (v.hasDerivAt x))
    refine (h2.mul h3).congr_deriv ?_
    have o1 := congrArg (eval x) (gegenbauer_ode lam i)
    have o2 := congrArg (eval x) (gegenbauer_ode lam j)
    simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C] at o1 o2
    rw [← hy] at o1
    rw [← hv] at o2
    have e : W x = (1 - x ^ 2) ^ (lam - 1 / 2) * (1 - x ^ 2) := by
      rcases h0.eq_or_lt with h4 | h4
      · simp only [hW, ← h4, mul_zero]
        exact Real.zero_rpow (by linarith)
      · simp only [hW]
        rw [← Real.rpow_add_one h4.ne']
        congr 1; ring
    rw [e, show lam + 1 / 2 - 1 = lam - 1 / 2 by ring]
    simp only [Pi.sub_apply, Pi.mul_apply]
    linear_combination (1 - x ^ 2) ^ (lam - 1 / 2) * (y.eval x * o2 - v.eval x * o1)
  have hint := integral_eq_sub_of_hasDerivAt hF
    ((continuous_const.mul ((y.continuous.mul v.continuous).mul hcw)).intervalIntegrable _ _)
  have hW1 : W 1 = 0 := by
    simp only [hW]; norm_num; exact Real.zero_rpow (by linarith)
  have hW2 : W (-1) = 0 := by
    simp only [hW]; norm_num; exact Real.zero_rpow (by linarith)
  rw [hW1, hW2, zero_mul, zero_mul, sub_zero, intervalIntegral.integral_const_mul] at hint
  refine (mul_eq_zero.1 hint).resolve_left fun h0 => hij ?_
  have h5 : ((i : ℝ) - j) * (i + j + 2 * lam) = 0 := by linear_combination h0
  have h6 : (0 : ℝ) < i + j + 2 * lam := by positivity
  have := (mul_eq_zero.1 h5).resolve_right h6.ne'
  exact_mod_cast sub_eq_zero.1 this

theorem gegenbauer_norm_pos {lam : ℝ} (h : 1 / 2 ≤ lam) (j : ℕ) :
    0 < ∫ x in (-1 : ℝ)..1, (gegenbauer lam j).eval x * (gegenbauer lam j).eval x *
      (1 - x ^ 2) ^ (lam - 1 / 2) := by
  have hcw := continuous_weight (show 0 ≤ lam - 1 / 2 by linarith)
  have hc : Continuous fun x => (gegenbauer lam j).eval x * (gegenbauer lam j).eval x *
      (1 - x ^ 2) ^ (lam - 1 / 2) :=
    ((gegenbauer lam j).continuous.mul (gegenbauer lam j).continuous).mul hcw
  have h1 := gegenbauer_eval_one lam j
  have h2 := gegenbauerOne_pos (show 0 < lam by linarith) j
  -- a point of (0, 1) where the polynomial is positive
  have h3 : ∀ᶠ x in nhds (1 : ℝ), 0 < (gegenbauer lam j).eval x :=
    (gegenbauer lam j).continuous.continuousAt.eventually_const_lt (h2.trans_eq h1.symm)
  obtain ⟨e, he, h4⟩ := Metric.eventually_nhds_iff.1 h3
  set c : ℝ := 1 - min (e / 2) (1 / 2) with hcdef
  have hm : 0 < min (e / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have hm1 : min (e / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hm2 : min (e / 2) (1 / 2) ≤ e / 2 := min_le_left _ _
  refine integral_pos (by norm_num) hc.continuousOn (fun x hx => ?_) ⟨c, ⟨by linarith, by linarith⟩, ?_⟩
  · refine mul_nonneg (mul_self_nonneg _) (Real.rpow_nonneg ?_ _)
    nlinarith [hx.1, hx.2]
  · have h5 : 0 < (gegenbauer lam j).eval c := h4 (by
      rw [Real.dist_eq, hcdef, sub_sub_cancel_left, abs_neg, abs_of_pos hm]; linarith)
    exact mul_pos (mul_pos h5 h5) (Real.rpow_pos_of_pos (by nlinarith) _)

/-- (F3) of the written proof. -/
theorem integral_eq_spinCoeff {D : ℝ} (hD : 4 ≤ D) (J : ℕ) : ∃ h : ℝ, 0 < h ∧ ∀ f : ℝ[X],
    ∫ x in (-1 : ℝ)..1, f.eval x * (gegenbauer ((D - 3) / 2) J).eval x *
      (1 - x ^ 2) ^ ((D - 3) / 2 - 1 / 2) = h * spinCoeff D f J := by
  set lam := (D - 3) / 2 with hlam
  have h1 : 1 / 2 ≤ lam := by rw [hlam]; linarith
  have h0 : 0 < lam := by linarith
  have hcw := continuous_weight (show 0 ≤ lam - 1 / 2 by linarith)
  refine ⟨_, gegenbauer_norm_pos h1 J, fun f => ?_⟩
  have hint : ∀ g : ℝ[X], IntervalIntegrable (fun x => g.eval x * (gegenbauer lam J).eval x *
      (1 - x ^ 2) ^ (lam - 1 / 2)) volume (-1) 1 := fun g =>
    ((g.continuous.mul (gegenbauer lam J).continuous).mul hcw).intervalIntegrable _ _
  rw [spinCoeff_eq_repr (by linarith)]
  obtain ⟨b, rfl⟩ := (gegenbauerBasis lam h0).repr.symm.surjective f
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq =>
    rw [map_add]
    simp only [eval_add, add_mul]
    rw [intervalIntegral.integral_add (hint _) (hint _), hp, hq, map_add, Finsupp.add_apply, mul_add]
  | single i a =>
    rw [Module.Basis.repr_symm_single, gegenbauerBasis_apply]
    simp only [eval_smul, smul_eq_mul, mul_assoc]
    rw [intervalIntegral.integral_const_mul, map_smul, ← gegenbauerBasis_apply lam h0 i, Module.Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, gegenbauerBasis_apply]
    simp only [← mul_assoc]
    by_cases hi : i = J
    · subst hi; simp; ring
    · rw [gegenbauer_orthogonal h1 hi]; simp [hi]

end SharpCriticalDimensionsStringResidues
