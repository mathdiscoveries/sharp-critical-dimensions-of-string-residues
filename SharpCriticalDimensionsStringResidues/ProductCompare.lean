/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Comparing a product with an exponential

The product `∏ (1 - s / j)^(e_j)` over `1 ≤ j ≤ N`, with natural exponents `e_j`, is compared with the exponential that has the same value and the same
logarithmic derivative at a real point `s₀ < 1`. The relative error at a complex `s` is at most
`exp (Q |s - s₀|²) - 1`, where `Q` is three times `∑ e_j / (j - s₀)²`. The bound holds for every `s`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Finset

/-- One factor: `(1 - w) e^w` is close to 1, with an error of second order. -/
theorem norm_factor_sub_one_le (w : ℂ) : ‖(1 - w) * Complex.exp w - 1‖ ≤ Real.exp (3 * ‖w‖ ^ 2) - 1 := by
  rcases le_total ‖w‖ 1 with h | h
  · have h1 := Complex.norm_exp_sub_one_sub_id_le h
    have h2 := Complex.norm_exp_sub_one_le h
    have e : (1 - w) * Complex.exp w - 1 = (Complex.exp w - 1 - w) - w * (Complex.exp w - 1) := by ring
    have h3 : ‖w * (Complex.exp w - 1)‖ ≤ 2 * ‖w‖ ^ 2 := by
      rw [norm_mul]
      calc _ ≤ ‖w‖ * (2 * ‖w‖) := by gcongr
        _ = _ := by ring
    rw [e]
    have h4 := Real.add_one_le_exp (3 * ‖w‖ ^ 2)
    linarith [norm_sub_le (Complex.exp w - 1 - w) (w * (Complex.exp w - 1))]
  · have h1 : ‖(1 - w) * Complex.exp w - 1‖ ≤ (1 + ‖w‖) * Real.exp ‖w‖ + 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_one]
      gcongr
      · exact (norm_sub_le _ _).trans (by rw [norm_one])
      · exact Complex.norm_exp_le_exp_norm w
    have h2 : (1 + ‖w‖) * Real.exp ‖w‖ ≤ Real.exp (2 * ‖w‖) := by
      have := Real.add_one_le_exp ‖w‖
      rw [two_mul, Real.exp_add]; gcongr; linarith
    have h3 : Real.exp 1 * Real.exp (2 * ‖w‖) ≤ Real.exp (3 * ‖w‖ ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    have h4 := Real.exp_one_gt_d9
    have h5 : Real.exp 2 ≤ Real.exp (2 * ‖w‖) := Real.exp_le_exp.2 (by linarith)
    have h6 : (3 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
    nlinarith

theorem norm_mul_sub_one_le {a b : ℂ} {x y : ℝ} (ha : ‖a - 1‖ ≤ Real.exp x - 1) (hb : ‖b - 1‖ ≤ Real.exp y - 1) :
    ‖a * b - 1‖ ≤ Real.exp (x + y) - 1 := by
  have e : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
  rw [e, Real.exp_add]
  have h1 : ‖(a - 1) * (b - 1)‖ ≤ (Real.exp x - 1) * (Real.exp y - 1) := by
    rw [norm_mul]; exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
  have h2 := norm_add_le ((a - 1) * (b - 1) + (a - 1)) (b - 1)
  have h3 := norm_add_le ((a - 1) * (b - 1)) (a - 1)
  linarith

theorem norm_pow_sub_one_le {a : ℂ} {x : ℝ} (ha : ‖a - 1‖ ≤ Real.exp x - 1) (k : ℕ) :
    ‖a ^ k - 1‖ ≤ Real.exp (k * x) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    refine (norm_mul_sub_one_le ih ha).trans (le_of_eq ?_)
    congr 2; push_cast; ring

/-- The weighted product `∏ (1 - s / j)^(e_j)` over `1 ≤ j ≤ N`. -/
def wprod (N : ℕ) (e : ℕ → ℕ) (s : ℂ) : ℂ := ∏ j ∈ Icc 1 N, (1 - s / j) ^ e j

/-- The value of the weighted product at a real point. -/
def wprodR (N : ℕ) (e : ℕ → ℕ) (s : ℝ) : ℝ := ∏ j ∈ Icc 1 N, (1 - s / j) ^ e j

/-- Minus the logarithmic derivative of the weighted product at a real point. -/
def slopeSum (N : ℕ) (e : ℕ → ℕ) (s : ℝ) : ℝ := ∑ j ∈ Icc 1 N, e j / (j - s)

/-- Three times the sum of the squares that control the second order. -/
def curvSum (N : ℕ) (e : ℕ → ℕ) (s : ℝ) : ℝ := 3 * ∑ j ∈ Icc 1 N, e j / (j - s) ^ 2

theorem wprodR_pos {N : ℕ} {e : ℕ → ℕ} {s : ℝ} (hs : s < 1) : 0 < wprodR N e s := by
  refine prod_pos fun j hj => pow_pos ?_ _
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

/-- The comparison of the product with the exponential, for every complex `s`. -/
theorem norm_wprod_sub_le (N : ℕ) (e : ℕ → ℕ) {s₀ : ℝ} (hs : s₀ < 1) (s : ℂ) :
    ‖wprod N e s - wprodR N e s₀ * Complex.exp (-(slopeSum N e s₀) * (s - s₀))‖ ≤
      wprodR N e s₀ * Real.exp (-(slopeSum N e s₀) * (s.re - s₀)) *
        (Real.exp (curvSum N e s₀ * ‖s - s₀‖ ^ 2) - 1) := by
  have hpos := wprodR_pos (N := N) (e := e) hs
  set w : ℕ → ℂ := fun j => (s - s₀) / (j - s₀) with hw
  have hj0 : ∀ j ∈ Icc 1 N, (0 : ℝ) < j - s₀ := fun j hj => by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
    linarith
  have h1 : wprod N e s = wprodR N e s₀ * Complex.exp (-(slopeSum N e s₀) * (s - s₀)) *
      ∏ j ∈ Icc 1 N, ((1 - w j) * Complex.exp (w j)) ^ e j := by
    have e1 : Complex.exp (-(slopeSum N e s₀) * (s - s₀)) = ∏ j ∈ Icc 1 N, Complex.exp (-(w j)) ^ e j := by
      simp only [← Complex.exp_nat_mul]
      rw [← Complex.exp_sum, slopeSum]
      congr 1
      push_cast
      rw [← sum_neg_distrib, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [hw]; ring
    rw [e1, wprod, wprodR]
    push_cast
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    rw [← mul_pow, ← mul_pow]
    congr 1
    have h2 : (j : ℂ) - s₀ ≠ 0 := by exact_mod_cast (hj0 j hj).ne'
    have h3 : (j : ℂ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by have := (mem_Icc.1 hj).1; omega)
    have h4 : Complex.exp (-(w j)) * Complex.exp (w j) = 1 := by rw [← Complex.exp_add]; simp
    have h5 : (1 - s / j : ℂ) = (1 - s₀ / j) * (1 - w j) := by rw [hw]; field_simp; ring
    rw [h5]
    linear_combination -((1 - s₀ / j : ℂ) * (1 - w j)) * h4
  have h2 : ‖∏ j ∈ Icc 1 N, ((1 - w j) * Complex.exp (w j)) ^ e j - 1‖ ≤
      Real.exp (curvSum N e s₀ * ‖s - s₀‖ ^ 2) - 1 := by
    have h3 : curvSum N e s₀ * ‖s - s₀‖ ^ 2 = ∑ j ∈ Icc 1 N, e j * (3 * ‖w j‖ ^ 2) := by
      rw [curvSum, mul_assoc, sum_mul, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have : ‖w j‖ = ‖s - s₀‖ / (j - s₀) := by
        rw [hw]; simp only [norm_div]
        congr 1
        rw [show (j : ℂ) - s₀ = ((j - s₀ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hj0 j hj)]
      rw [this, div_pow]; ring
    rw [h3]
    induction Icc 1 N using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [prod_insert ha, sum_insert ha]
      exact norm_mul_sub_one_le (norm_pow_sub_one_le (norm_factor_sub_one_le _) _) ih
  have h3 : wprod N e s - wprodR N e s₀ * Complex.exp (-(slopeSum N e s₀) * (s - s₀)) =
      wprodR N e s₀ * Complex.exp (-(slopeSum N e s₀) * (s - s₀)) *
        (∏ j ∈ Icc 1 N, ((1 - w j) * Complex.exp (w j)) ^ e j - 1) := by rw [h1]; ring
  rw [h3, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, Complex.norm_exp]
  have h4 : (-(slopeSum N e s₀ : ℂ) * (s - s₀)).re = -(slopeSum N e s₀) * (s.re - s₀) := by
    simp [Complex.mul_re]
  rw [h4]
  gcongr

end SharpCriticalDimensionsStringResidues
