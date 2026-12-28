/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.WeightedProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Chebyshev power sums over the grid

The sum of `T_{2 i}` over the zeros `1 - 2 j / n` is compared with an integral. The result: for `n ≥ 3`, `m ≥ 1`,
`i ≥ 1`, `0 ≤ β ≤ 1` and multiplicities as in `IsWeight`, the coefficient `recWeight n e m β i` of the recursion
differs from `k n / (4 i² - 1)` by at most `21 i² + m`. This takes the place of formula (5.3) of the written proof.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial Finset

theorem abs_chebT_le {z : ℝ} (hz : |z| ≤ 1) (i : ℕ) : |chebT z i| ≤ 1 :=
  Polynomial.Chebyshev.abs_eval_T_real_le_one (i : ℤ) hz

/-- The Lipschitz bound with which the sum over the grid is compared with the integral. -/
theorem abs_chebT_sub_le (i : ℕ) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |chebT x (2 * i) - chebT y (2 * i)| ≤ 4 * (i : ℝ) ^ 2 * |x - y| := by
  have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := fun x => chebT x (2 * i)) (C := 4 * (i : ℝ) ^ 2) (x := y) (y := x)
    (fun z _ => (Polynomial.differentiable _).differentiableAt) (fun z hz => by
      simp only [chebT]
      rw [Polynomial.deriv, Real.norm_eq_abs]
      have := Polynomial.Chebyshev.abs_iterate_derivative_T_real_le ((2 * i : ℕ) : ℤ) 1
        (abs_le.2 ⟨hz.1, hz.2⟩)
      rw [Function.iterate_one, Polynomial.Chebyshev.derivative_T_eval_one] at this
      refine this.trans (le_of_eq ?_)
      push_cast; ring) (abs_le.1 hy) (abs_le.1 hx)
  simpa [Real.norm_eq_abs] using h

/-- An antiderivative of `T_{2 i}`. -/
def chebAnti (i : ℕ) : ℝ[X] :=
  C (1 / 2) * (C (1 / (2 * (i : ℝ) + 1)) * Chebyshev.T ℝ (2 * i + 1)
    - C (1 / (2 * (i : ℝ) - 1)) * Chebyshev.T ℝ (2 * i - 1))

theorem chebAnti_derivative {i : ℕ} (hi : 1 ≤ i) (x : ℝ) :
    (derivative (chebAnti i)).eval x = chebT x (2 * i) := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h1 : 2 * (i : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 2 * (i : ℝ) - 1 ≠ 0 := by linarith
  have h := congrArg (eval x) (Chebyshev.two_mul_T_eq_U_sub_U ℝ (2 * (i : ℤ) - 2))
  rw [show 2 * (i : ℤ) - 2 + 2 = 2 * i by ring] at h
  simp only [eval_mul, eval_sub, eval_ofNat] at h
  rw [chebAnti, derivative_C_mul, derivative_sub, derivative_C_mul, derivative_C_mul,
    Chebyshev.T_derivative_eq_U, Chebyshev.T_derivative_eq_U, show 2 * (i : ℤ) + 1 - 1 = 2 * i by ring,
    show 2 * (i : ℤ) - 1 - 1 = 2 * i - 2 by ring, chebT]
  simp only [eval_mul, eval_sub, eval_C, eval_intCast]
  push_cast
  field_simp
  linarith

theorem chebAnti_one_sub {i : ℕ} (hi : 1 ≤ i) :
    (chebAnti i).eval 1 - (chebAnti i).eval (-1) = -2 / (4 * (i : ℝ) ^ 2 - 1) := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h1 : 2 * (i : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 2 * (i : ℝ) - 1 ≠ 0 := by linarith
  have h3 : 4 * (i : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have o1 : ((2 * (i : ℤ) + 1).negOnePow : ℤ) = -1 := by
    rw [Int.negOnePow_odd _ ⟨i, by ring⟩]; rfl
  have o2 : ((2 * (i : ℤ) - 1).negOnePow : ℤ) = -1 := by
    rw [Int.negOnePow_odd _ ⟨i - 1, by ring⟩]; rfl
  simp only [chebAnti, eval_mul, eval_sub, eval_C, Chebyshev.T_eval_one, Chebyshev.T_eval_neg_one, o1, o2]
  have h4 : (1 / (2 * (i : ℝ) + 1) - 1 / (2 * (i : ℝ) - 1)) = -2 / (4 * (i : ℝ) ^ 2 - 1) := by
    rw [div_sub_div _ _ h1 h2, show 4 * (i : ℝ) ^ 2 - 1 = (2 * i + 1) * (2 * i - 1) by ring]
    congr 1; ring
  rw [← h4]
  push_cast
  ring

/-- The sum over the grid with the endpoint `j = 0`, which is `x = 1`, included, compared with the integral. -/
theorem abs_grid_sum_sub {n i : ℕ} (hn : 1 ≤ n) (hi : 1 ≤ i) :
    |∑ j ∈ range n, chebT (gridZero n j) (2 * i) + n / (4 * (i : ℝ) ^ 2 - 1)| ≤ 8 * (i : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : ∀ j ≤ n, |gridZero n j| ≤ 1 := by
    intro j hj
    have h1 : (j : ℝ) ≤ n := by exact_mod_cast hj
    have h2 : 2 * (j : ℝ) / n ≤ 2 := by rw [div_le_iff₀ hn0]; linarith
    have h3 : 0 ≤ 2 * (j : ℝ) / n := by positivity
    rw [gridZero, abs_le]; constructor <;> linarith
  have hstep : ∀ j ∈ range n, |chebT (gridZero n j) (2 * i)
      - n / 2 * ((chebAnti i).eval (gridZero n j) - (chebAnti i).eval (gridZero n (j + 1)))| ≤
      8 * (i : ℝ) ^ 2 / n := by
    intro j hj
    rw [mem_range] at hj
    have hlt : gridZero n (j + 1) < gridZero n j := by
      rw [gridZero, gridZero]; push_cast
      gcongr; linarith
    obtain ⟨ξ, hξ, hξ'⟩ := exists_deriv_eq_slope (fun x => (chebAnti i).eval x) hlt
      (Polynomial.continuous _).continuousOn (Polynomial.differentiable _).differentiableOn
    rw [Polynomial.deriv, chebAnti_derivative hi] at hξ'
    have hd : gridZero n j - gridZero n (j + 1) = 2 / n := by
      rw [gridZero, gridZero]; push_cast; field_simp; ring
    rw [hd] at hξ'
    have e : n / 2 * ((chebAnti i).eval (gridZero n j) - (chebAnti i).eval (gridZero n (j + 1))) =
        chebT ξ (2 * i) := by rw [hξ']; field_simp
    rw [e]
    have hξ1 : |ξ| ≤ 1 := abs_le.2 ⟨(abs_le.1 (hz (j + 1) hj)).1.trans hξ.1.le,
      hξ.2.le.trans (abs_le.1 (hz j hj.le)).2⟩
    refine (abs_chebT_sub_le i (hz j hj.le) hξ1).trans ?_
    have : |gridZero n j - ξ| ≤ 2 / n := by
      rw [abs_of_pos (by linarith [hξ.2])]; linarith [hξ.1]
    calc _ ≤ 4 * (i : ℝ) ^ 2 * (2 / n) := by gcongr
      _ = _ := by ring
  have hsum := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hstep)
  rw [sum_const, card_range, nsmul_eq_mul, sum_sub_distrib, ← mul_sum,
    sum_range_sub' (fun j => (chebAnti i).eval (gridZero n j)) n] at hsum
  have e0 : gridZero n 0 = 1 := by simp [gridZero]
  have e1 : gridZero n n = -1 := by rw [gridZero]; field_simp; norm_num
  rw [e0, e1, chebAnti_one_sub hi] at hsum
  refine le_trans (le_of_eq (congrArg abs ?_)) (hsum.trans (le_of_eq ?_))
  · ring
  · field_simp

/-- The estimate of the coefficients of the recursion that `HighSpins` uses for small `i`. -/
theorem abs_recWeight_sub {n k m i : ℕ} {e : ℕ → ℕ} (he : IsWeight n k e) (hn : 3 ≤ n) (hm : 1 ≤ m)
    (hi : 1 ≤ i) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    |recWeight n e m β i - k * n / (4 * (i : ℝ) ^ 2 - 1)| ≤ 21 * (i : ℝ) ^ 2 + m := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast he.le_two
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hz : ∀ j ∈ Icc 1 (n - 1), |chebT (gridZero n j) (2 * i)| ≤ 1 := by
    intro j hj
    rw [mem_Icc] at hj
    refine abs_chebT_le ?_ _
    have h1 : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
    have h2 : 2 * (j : ℝ) / n ≤ 2 := by rw [div_le_iff₀ hn0]; linarith
    have h3 : 0 ≤ 2 * (j : ℝ) / n := by positivity
    rw [gridZero, abs_le]; constructor <;> linarith
  set S := ∑ j ∈ Icc 1 (n - 1), chebT (gridZero n j) (2 * i) with hS
  have hg := abs_grid_sum_sub (show 1 ≤ n by omega) hi
  have h2 : ∑ j ∈ range n, chebT (gridZero n j) (2 * i) = 1 + S := by
    have : range n = insert 0 (Icc 1 (n - 1)) := by
      ext j; rw [mem_range, mem_insert, mem_Icc]; omega
    rw [this, sum_insert (by simp)]
    congr 1
    rw [gridZero, chebT]; simp
  rw [h2] at hg
  have h3 : |k * S - ∑ j ∈ Icc 1 (n - 1), (e j : ℝ) * chebT (gridZero n j) (2 * i)| ≤ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    have h4 : ∀ j ∈ Icc 1 (n - 1), j ∉ ({1, n - 1} : Finset ℕ) →
        (k : ℝ) * chebT (gridZero n j) (2 * i) - e j * chebT (gridZero n j) (2 * i) = 0 := by
      intro j hj hj'
      rw [mem_Icc] at hj
      simp only [mem_insert, mem_singleton, not_or] at hj'
      rw [he.inner j (mem_Icc.2 (by omega)), sub_self]
    rw [← sum_subset (s₁ := {1, n - 1}) (fun j hj => by
      simp only [mem_insert, mem_singleton] at hj; rw [mem_Icc]; omega) h4]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h5 : ∀ j ∈ ({1, n - 1} : Finset ℕ),
        |(k : ℝ) * chebT (gridZero n j) (2 * i) - e j * chebT (gridZero n j) (2 * i)| ≤ 1 := by
      intro j hj
      have hj' : j ∈ Icc 1 (n - 1) := by
        simp only [mem_insert, mem_singleton] at hj; rw [mem_Icc]; omega
      obtain ⟨b1, b2⟩ := he.bound j hj'
      have b1' : (1 : ℝ) ≤ e j := by exact_mod_cast b1
      have b2' : (e j : ℝ) ≤ k := by exact_mod_cast b2
      rw [← sub_mul, abs_mul, abs_of_nonneg (by linarith)]
      calc _ ≤ 1 * 1 := mul_le_mul (by linarith) (hz j hj') (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    refine (sum_le_card_nsmul _ _ 1 h5).trans ?_
    rw [nsmul_eq_mul, mul_one]
    exact_mod_cast card_le_two
  have h4 : 0 ≤ ((m : ℝ) - 1) * β ^ i := mul_nonneg (by linarith) (by positivity)
  have h5 : ((m : ℝ) - 1) * β ^ i ≤ m - 1 :=
    mul_le_of_le_one_right (by linarith) (pow_le_one₀ h0 h1)
  have h6 : |(k : ℝ) * (1 + S + n / (4 * (i : ℝ) ^ 2 - 1))| ≤ 2 * (8 * (i : ℝ) ^ 2) := by
    rw [abs_mul, abs_of_nonneg hk0]; gcongr
  have e : (k : ℝ) * (1 + S + n / (4 * (i : ℝ) ^ 2 - 1)) = k + k * S + k * n / (4 * (i : ℝ) ^ 2 - 1) := by ring
  rw [e] at h6
  rw [recWeight, abs_le]
  have h6' := abs_le.1 h6
  have h3' := abs_le.1 h3
  constructor <;> nlinarith

/-- The bound for the coefficients of the recursion that `HighSpins` uses for large `i`. -/
theorem abs_recWeight_le {n k m i : ℕ} {e : ℕ → ℕ} (he : IsWeight n k e) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) : |recWeight n e m β i| ≤ 2 * n + m := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h4 : 0 ≤ ((m : ℝ) - 1) * β ^ i := mul_nonneg (by linarith) (by positivity)
  have h5 : ((m : ℝ) - 1) * β ^ i ≤ m - 1 :=
    mul_le_of_le_one_right (by linarith) (pow_le_one₀ h0 h1)
  have h2 : |∑ j ∈ Icc 1 (n - 1), (e j : ℝ) * chebT (gridZero n j) (2 * i)| ≤ 2 * n := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ 2 fun j hj => ?_).trans ?_
    · have hb : (e j : ℝ) ≤ 2 := by exact_mod_cast (he.bound j hj).2.trans he.le_two
      rw [mem_Icc] at hj
      have h1 : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
      have h2 : 2 * (j : ℝ) / n ≤ 2 := by rw [div_le_iff₀ hn0]; linarith
      have h3 : 0 ≤ 2 * (j : ℝ) / n := by positivity
      have h6 : |chebT (gridZero n j) (2 * i)| ≤ 1 := by
        refine abs_chebT_le ?_ _
        rw [gridZero, abs_le]; constructor <;> linarith
      rw [abs_mul, Nat.abs_cast]
      calc _ ≤ (2 : ℝ) * 1 := by gcongr
        _ = _ := mul_one _
    · rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_sub hn]; push_cast; linarith
  have h2' := abs_le.1 h2
  rw [recWeight, abs_le]
  constructor <;> linarith

end SharpCriticalDimensionsStringResidues
