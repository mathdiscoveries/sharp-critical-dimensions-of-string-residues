/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.LowSpins
public import SharpCriticalDimensionsStringResidues.Moments
public import SharpCriticalDimensionsStringResidues.ZetaSums

/-!
# The integrand of the lowest coefficient

Here `expProd m z` is the product `∏_{1 ≤ i ≤ m} (1 + z / i) e^(-z / i)` and `H` is the harmonic number
`1 + 1/2 + ⋯ + 1/(n-2)`. By `shape_factor`, for `n ≥ 4` and `|z| ≤ 1` the shape of `f_n` at `s = 1 - z` is
`frontConst · z G(z) · lastFactor · e^(k H z)`, where `G(z)` is `expProd (n - 2) z` for `P_n` and its square for `R_n`
and `S_n`. This is formula (2.4) of the written proof with partial products in place of Gamma functions. The
product `slowTotal` of the slowly varying factors is within `6 log n / n` of 1 if `n ≥ 100`, `log n ≥ 20`,
`0 ≤ s ≤ 2` and `3 / 2 ≤ lam ≤ 2 log n + 3 / 2`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial MeasureTheory intervalIntegral Filter Topology

theorem prod_shift_P (z : ℝ) (m : ℕ) : ∏ j ∈ Finset.Icc 1 (m + 1), (1 - (1 - z) / (j : ℝ)) =
    1 / ((m : ℝ) + 1) * z * ∏ i ∈ Finset.Icc 1 m, (1 + z / (i : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_Icc_succ_top (by omega)]
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem prod_shift_Q (z : ℝ) (m : ℕ) : ∏ j ∈ Finset.Icc 2 (m + 1), (1 - (1 - z) / (j : ℝ)) =
    1 / ((m : ℝ) + 1) * ∏ i ∈ Finset.Icc 1 m, (1 + z / (i : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_Icc_succ_top (by omega)]
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem prod_eq_expProd (z : ℝ) (m : ℕ) : ∏ i ∈ Finset.Icc 1 m, (1 + z / (i : ℝ)) =
    expProd m z * Real.exp (z * powerSum 1 m) := by
  rw [expProd, Finset.prod_mul_distrib, ← Real.exp_sum, mul_assoc, ← Real.exp_add]
  have : ∑ i ∈ Finset.Icc 1 m, -(z / (i : ℝ)) + z * powerSum 1 m = 0 := by
    rw [powerSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by rw [pow_one]; ring
  rw [this, Real.exp_zero, mul_one]

/-- The constant in front. -/
def frontConst : Family → ℕ → ℝ
  | .P, n => 1 / ((n : ℝ) - 1)
  | .R, n => 1 / (((n : ℝ) - 1) * (n - 2))
  | .S, n => 1 / (((n : ℝ) - 1) * (n - 2))

/-- The last factor of the second product. -/
def lastFactor : Family → ℕ → ℝ → ℝ
  | .P, _, _ => 1
  | .R, n, z => (1 + z / ((n : ℝ) - 2))⁻¹
  | .S, n, z => (1 + z / ((n : ℝ) - 2))⁻¹

theorem shape_factor (f : Family) {n : ℕ} (hn : 4 ≤ n) {z : ℝ} (hz : |z| ≤ 1) :
    shape f n (1 - z) = frontConst f n * (z * expProd (n - 2) z ^ rateN f * lastFactor f n z) *
      Real.exp (rate f * powerSum 1 (n - 2) * z) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hP : prodP n (1 - z) = 1 / ((n : ℝ) - 1) * z * (expProd (n - 2) z *
      Real.exp (z * powerSum 1 (n - 2))) := by
    have h := prod_shift_P z (n - 2)
    rw [show n - 2 + 1 = n - 1 by omega, prod_eq_expProd, Nat.cast_sub (by omega)] at h
    rw [prodP, h]
    congr 3; push_cast; ring
  have hzn : 0 < 1 + z / ((n : ℝ) - 2) := by
    have : -(1 / 2) ≤ z / ((n : ℝ) - 2) := by
      rw [le_div_iff₀ (by linarith)]; linarith [(abs_le.1 hz).1]
    linarith
  have hQ : prodQ n (1 - z) = 1 / ((n : ℝ) - 2) * (expProd (n - 2) z *
      Real.exp (z * powerSum 1 (n - 2))) * (1 + z / ((n : ℝ) - 2))⁻¹ := by
    have h := prod_shift_Q z (n - 3)
    have h2 := prod_eq_expProd z (n - 2)
    rw [show n - 2 = n - 3 + 1 by omega, Finset.prod_Icc_succ_top (by omega),
      show n - 3 + 1 = n - 2 by omega, Nat.cast_sub (by omega)] at h2
    rw [show n - 3 + 1 = n - 2 by omega, Nat.cast_sub (by omega)] at h
    rw [prodQ, h, ← h2]
    push_cast
    rw [show (n : ℝ) - 3 + 1 = n - 2 by ring, ← mul_assoc, mul_assoc _ (1 + z / ((n : ℝ) - 2)),
      mul_inv_cancel₀ hzn.ne', mul_one]
  have hPQ : prodP n (1 - z) * prodQ n (1 - z) = 1 / (((n : ℝ) - 1) * (n - 2)) *
      (z * expProd (n - 2) z ^ 2 * (1 + z / ((n : ℝ) - 2))⁻¹) *
        Real.exp (2 * powerSum 1 (n - 2) * z) := by
    have h3 : Real.exp (2 * powerSum 1 (n - 2) * z) = Real.exp (z * powerSum 1 (n - 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hP, hQ, h3, one_div_mul_eq_div, one_div, one_div, mul_inv]
    ring
  cases f
  · simp only [shape, frontConst, rateN, lastFactor, rate]
    rw [hP, pow_one, mul_one, one_mul, mul_comm (powerSum 1 (n - 2)) z]; ring
  · exact hPQ
  · exact hPQ

/-- The slowly varying factor of the whole integrand. -/
def slowTotal (f : Family) (n : ℕ) (lam s : ℝ) : ℝ :=
  lastFactor f n (1 - s) * slowFactor f n (1 - 2 * s / n) * (1 - 2 * s / n) ^ lowestIndex f n *
    (1 - s / n) ^ (lam - 1 / 2)

theorem abs_slowTotal_sub (f : Family) {n : ℕ} (hn : 100 ≤ n) (hL : 20 ≤ Real.log n) {lam : ℝ}
    (hl : 3 / 2 ≤ lam) (hl2 : lam ≤ 2 * Real.log n + 3 / 2) {s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) :
    |slowTotal f n lam s - 1| ≤ 6 * Real.log n / n := by
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set u : ℝ := 1 / n with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 100 := by rw [hu]; gcongr
  have hsu : s / n = s * u := by rw [hu]; ring
  have h2su : 2 * s / n = 2 * s * u := by rw [hu]; ring
  have hsu0 : 0 ≤ s * u := by positivity
  have hsu2 : s * u ≤ 2 * u := by gcongr
  have a1 : |lastFactor f n (1 - s) - 1| ≤ 4 * u := by
    have key : |(1 + (1 - s) / ((n : ℝ) - 2))⁻¹ - 1| ≤ 4 * u := by
      set v := (1 - s) / ((n : ℝ) - 2) with hv
      have hv1 : |v| ≤ 2 * u := by
        rw [hv, abs_div, abs_of_pos (show (0 : ℝ) < n - 2 by linarith), div_le_iff₀ (by linarith), hu]
        have : |1 - s| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        refine this.trans ?_
        rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hn0]; linarith
      have hv2 := abs_le.1 hv1
      have hv3 : 1 / 2 ≤ 1 + v := by linarith [hv2.1]
      have e : (1 + v)⁻¹ - 1 = -v * (1 + v)⁻¹ := by field_simp; ring
      have hv4 : (1 + v)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (1 + v)⁻¹)]
      calc |v| * (1 + v)⁻¹ ≤ 2 * u * 2 := by gcongr
        _ = _ := by ring
    cases f
    · simp only [lastFactor, sub_self, abs_zero]; positivity
    · exact key
    · exact key
  have a2 := slowFactor_bounds f (show 4 ≤ n by omega)
    (sq_le_one_of_range (n := n) (by omega) h0 (by linarith))
  have a2' : 1 - slowFactor f n (1 - 2 * s / n) ≤ 24 * u := by
    refine a2.2.2.trans ?_
    rw [h2su]
    nlinarith [sq_nonneg (s * u)]
  have a3 : 1 - 4 * u ≤ (1 - 2 * s / n) ^ lowestIndex f n ∧ (1 - 2 * s / n) ^ lowestIndex f n ≤ 1 := by
    have he := lowestIndex_le_one f n
    rw [h2su]
    interval_cases lowestIndex f n
    · rw [pow_zero]; exact ⟨by linarith, le_rfl⟩
    · rw [pow_one]; exact ⟨by linarith, by linarith⟩
  have a4 : 1 - 2 * (2 * Real.log n + 1) * u ≤ (1 - s / n) ^ (lam - 1 / 2) ∧
      (1 - s / n) ^ (lam - 1 / 2) ≤ 1 := by
    rw [hsu]
    constructor
    · have h5 := one_add_mul_self_le_rpow_one_add (s := -(s * u)) (by linarith)
        (p := lam - 1 / 2) (by linarith)
      rw [← sub_eq_add_neg] at h5
      refine le_trans ?_ h5
      have : (lam - 1 / 2) * (s * u) ≤ (2 * Real.log n + 1) * (2 * u) := by
        gcongr; linarith
      linarith
    · exact Real.rpow_le_one (by linarith) (by linarith) (by linarith)
  rw [slowTotal]
  set A := lastFactor f n (1 - s)
  set B := slowFactor f n (1 - 2 * s / n)
  set C' := (1 - 2 * s / (n : ℝ)) ^ lowestIndex f n
  set D := (1 - s / (n : ℝ)) ^ (lam - 1 / 2)
  have hLu : 0 ≤ Real.log n * u := by positivity
  have hB0 : 0 ≤ B := by linarith [a2.1]
  have hC0 : 0 ≤ C' := by linarith [a3.1]
  have hD0 : 0 ≤ D := by
    exact Real.rpow_nonneg (by rw [hsu]; linarith) _
  have p1 : B * C' * D ≤ 1 := (mul_le_of_le_one_left hD0 ((mul_le_of_le_one_left hC0 a2.2.1).trans a3.2)).trans a4.2
  have p2 : 1 - (30 + 4 * Real.log n) * u ≤ B * C' * D := by
    have h6 : 1 - (28 : ℝ) * u ≤ B * C' := by nlinarith [mul_nonneg (sub_nonneg.2 a2.2.1) (sub_nonneg.2 a3.2)]
    have h7 : B * C' ≤ 1 := (mul_le_of_le_one_left hC0 a2.2.1).trans a3.2
    nlinarith [mul_nonneg (sub_nonneg.2 h7) (sub_nonneg.2 a4.2)]
  have p3 : 0 ≤ B * C' * D := by positivity
  have e : A * B * C' * D - 1 = (A - 1) * (B * C' * D) + (B * C' * D - 1) := by ring
  rw [e, show 6 * Real.log n / n = 6 * Real.log n * u by rw [hu]; ring]
  refine (abs_add_le _ _).trans ?_
  have h8 : |(A - 1) * (B * C' * D)| ≤ 4 * u := by
    rw [abs_mul, abs_of_nonneg p3]
    calc _ ≤ 4 * u * 1 := by gcongr
      _ = _ := mul_one _
  have h9 : |B * C' * D - 1| ≤ (30 + 4 * Real.log n) * u := by
    rw [abs_le]; constructor <;> linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 30 + 4 * Real.log n) hu0.le]
  nlinarith

end SharpCriticalDimensionsStringResidues
