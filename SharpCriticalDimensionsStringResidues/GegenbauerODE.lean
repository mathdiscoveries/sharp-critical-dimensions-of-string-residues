/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.Expansion
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-!
# The differential equation of the Gegenbauer polynomials

The facts (F4) of the written proof that are used: the differential equation
`(1 - x²) y'' = (2 lam + 1) x y' - J (J + 2 lam) y` of `y = C_J^{(lam)}`, for every real `lam`, and for
`lam > 0` the bound `|C_J^{(lam)}(x)| ≤ C_J^{(lam)}(1)` on `[-1, 1]`, with
`C_J^{(lam)}(1) = ∏_{i<J} (2 lam + i) / (i + 1) > 0`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial

theorem gegenbauer_rec (lam : ℝ) (J : ℕ) : C ((J : ℝ) + 2) * gegenbauer lam (J + 2) =
    C (2 * ((J : ℝ) + 1 + lam)) * X * gegenbauer lam (J + 1)
      - C ((J : ℝ) + 2 * lam) * gegenbauer lam J := by
  have h : ((J : ℝ) + 2) * (1 / ((J : ℝ) + 2)) = 1 := by
    have : (J : ℝ) + 2 ≠ 0 := by positivity
    field_simp
  rw [gegenbauer, ← mul_assoc, ← C_mul, h, C_1, one_mul]

/-- The two first-order relations between neighbouring Gegenbauer polynomials. -/
theorem gegenbauer_deriv_rel (lam : ℝ) (J : ℕ) :
    derivative (gegenbauer lam (J + 1)) =
        X * derivative (gegenbauer lam J) + C ((J : ℝ) + 2 * lam) * gegenbauer lam J ∧
      X * derivative (gegenbauer lam (J + 1)) - derivative (gegenbauer lam J) =
        C ((J : ℝ) + 1) * gegenbauer lam (J + 1) := by
  induction J with
  | zero => simp [gegenbauer]; ring
  | succ J ih =>
    obtain ⟨h1, h2⟩ := ih
    have hr := gegenbauer_rec lam J
    have hd := congrArg derivative hr
    simp only [derivative_mul, derivative_sub, derivative_C, zero_mul, zero_add, derivative_X,
      mul_one] at hd
    have hJ : (C ((J : ℝ) + 2) : ℝ[X]) ≠ 0 := C_ne_zero.2 (by positivity)
    have g1 : derivative (gegenbauer lam (J + 1 + 1)) = X * derivative (gegenbauer lam (J + 1))
        + C (((J + 1 : ℕ) : ℝ) + 2 * lam) * gegenbauer lam (J + 1) := by
      refine mul_left_cancel₀ hJ ?_
      rw [hd]
      simp only [map_add, map_mul, C_1, Nat.cast_add, Nat.cast_one, C_ofNat] at h1 h2 ⊢
      linear_combination ((C (J : ℝ)) + 2 * C lam) * h2
    refine ⟨g1, ?_⟩
    rw [g1]
    have e : (C (((J + 1 : ℕ) : ℝ) + 1) : ℝ[X]) * gegenbauer lam (J + 1 + 1) =
        C ((J : ℝ) + 2) * gegenbauer lam (J + 2) := by
      congr 2; push_cast; ring
    rw [e, hr]
    simp only [map_add, map_mul, C_1, Nat.cast_add, Nat.cast_one, C_ofNat] at h1 h2 ⊢
    linear_combination -h1 + X * h2

/-- The differential equation, in polynomial form. -/
theorem gegenbauer_ode (lam : ℝ) (J : ℕ) :
    (1 - X ^ 2) * derivative (derivative (gegenbauer lam J)) =
      C (2 * lam + 1) * X * derivative (gegenbauer lam J)
        - C ((J : ℝ) * (J + 2 * lam)) * gegenbauer lam J := by
  cases J with
  | zero => simp [gegenbauer]
  | succ J =>
    obtain ⟨h1, h2⟩ := gegenbauer_deriv_rel lam J
    have h3 : (1 - X ^ 2) * derivative (gegenbauer lam (J + 1)) =
        -(C ((J : ℝ) + 1) * X * gegenbauer lam (J + 1)) + C ((J : ℝ) + 2 * lam) *
          gegenbauer lam J := by
      linear_combination h1 - X * h2
    have hd := congrArg derivative h3
    simp only [derivative_mul, derivative_sub, derivative_C, zero_mul, zero_add, derivative_X,
      mul_one, derivative_one, derivative_X_pow, derivative_add, derivative_neg] at hd
    simp only [map_add, map_mul, C_1, Nat.cast_add, Nat.cast_one, C_ofNat, Nat.cast_ofNat] at *
    norm_num at hd
    simp only [map_natCast] at *
    linear_combination hd - ((J : ℝ[X]) + 2 * C lam) * h2

/-- The value of the Gegenbauer polynomial at 1. -/
def gegenbauerOne (lam : ℝ) (J : ℕ) : ℝ := ∏ i ∈ Finset.range J, ((2 * lam + i) / ((i : ℝ) + 1))

theorem gegenbauerOne_succ (lam : ℝ) (J : ℕ) : gegenbauerOne lam (J + 1) =
    gegenbauerOne lam J * ((2 * lam + J) / ((J : ℝ) + 1)) := Finset.prod_range_succ _ _

theorem gegenbauerOne_pos {lam : ℝ} (h : 0 < lam) (J : ℕ) : 0 < gegenbauerOne lam J :=
  Finset.prod_pos fun i _ => by positivity

theorem gegenbauer_eval_one (lam : ℝ) (J : ℕ) :
    (gegenbauer lam J).eval 1 = gegenbauerOne lam J := by
  induction J using Nat.strong_induction_on with
  | _ J ih =>
    match J with
    | 0 => simp [gegenbauer, gegenbauerOne]
    | 1 => simp [gegenbauer, gegenbauerOne]
    | J + 2 =>
      rw [gegenbauer]
      simp only [eval_mul, eval_sub, eval_C, eval_X, ih (J + 1) (by omega), ih J (by omega),
        gegenbauerOne_succ]
      have h1 : (J : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (J : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (J : ℝ) + 1 + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring

theorem gegenbauer_eval_neg (lam : ℝ) (J : ℕ) (x : ℝ) :
    (gegenbauer lam J).eval (-x) = (-1) ^ J * (gegenbauer lam J).eval x := by
  induction J using Nat.strong_induction_on with
  | _ J ih =>
    match J with
    | 0 => simp [gegenbauer]
    | 1 => simp [gegenbauer]
    | J + 2 =>
      rw [gegenbauer]
      simp only [eval_mul, eval_sub, eval_C, eval_X, ih (J + 1) (by omega), ih J (by omega)]
      ring

/-- The bound by the value at 1, from the monotonicity of `y² + (1 - x²) y'² / (J (J + 2 lam))`. It
replaces the statement about the maximum in (F4). -/
theorem abs_gegenbauer_le {lam : ℝ} (h : 0 < lam) (J : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(gegenbauer lam J).eval x| ≤ gegenbauerOne lam J := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp [gegenbauer, gegenbauerOne]
  have key : ∀ z ∈ Set.Icc (0 : ℝ) 1, |(gegenbauer lam J).eval z| ≤ gegenbauerOne lam J := by
    intro z hz
    set y := gegenbauer lam J with hy
    set N : ℝ := (J : ℝ) * (J + 2 * lam) with hN
    have hN0 : 0 < N := by positivity
    let E : ℝ → ℝ := fun x => N * y.eval x ^ 2 + (1 - x ^ 2) * (derivative y).eval x ^ 2
    have hE : ∀ x, HasDerivAt E (4 * lam * x * (derivative y).eval x ^ 2) x := by
      intro x
      have h1 := (y.hasDerivAt x).pow 2
      have h2 := ((derivative y).hasDerivAt x).pow 2
      have h3 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x := by
        simpa using ((hasDerivAt_id x).pow 2).const_sub 1
      have ode := congrArg (eval x) (gegenbauer_ode lam J)
      simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C] at ode
      rw [← hy, ← hN] at ode
      refine ((h1.const_mul N).add (h3.mul h2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
      linear_combination 2 * (derivative y).eval x * ode
    have hm : MonotoneOn E (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun x _ => (hE x).continuousAt.continuousWithinAt)
        (fun x _ => (hE x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hE x).deriv]
      have := hx.1
      positivity
    have h1 := hm hz (Set.right_mem_Icc.2 zero_le_one) hz.2
    have h2 : E 1 = N * gegenbauerOne lam J ^ 2 := by
      simp only [E]; rw [hy, gegenbauer_eval_one]; ring
    have h3 : N * y.eval z ^ 2 ≤ E z := by
      have : 0 ≤ (1 - z ^ 2) * (derivative y).eval z ^ 2 :=
        mul_nonneg (by nlinarith [hz.1, hz.2]) (sq_nonneg _)
      simp only [E]; linarith
    have h4 : y.eval z ^ 2 ≤ gegenbauerOne lam J ^ 2 :=
      le_of_mul_le_mul_left (h3.trans (h1.trans h2.le)) hN0
    exact abs_le_of_sq_le_sq h4 (gegenbauerOne_pos h J).le
  rcases le_total 0 x with h0 | h0
  · exact key x ⟨h0, (abs_le.1 hx).2⟩
  · have := key (-x) ⟨by linarith, by linarith [(abs_le.1 hx).1]⟩
    rwa [gegenbauer_eval_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at this

end SharpCriticalDimensionsStringResidues
