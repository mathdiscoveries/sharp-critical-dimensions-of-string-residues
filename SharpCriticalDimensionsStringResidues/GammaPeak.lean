/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The peak of a Gamma weight

Pointwise bounds for `w^p e^(-w)` with `p ≥ 1` and `w ≥ 0`, also when it is multiplied by `exp (ε (w - p - 1)²)` with
`ε ≥ 0` and `16 ε (p + |w - p|) ≤ 1`. They have the size `p!` and decay on the scale `√p` around `w = p`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

/-- The source of the decay of the Gamma weight on both sides of its peak. -/
theorem one_add_le_exp_sub {y : ℝ} (hy : -1 ≤ y) : 1 + y ≤ Real.exp (y - y ^ 2 / (2 * (1 + |y|))) := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]
    have e : y - y ^ 2 / (2 * (1 + y)) = y * (2 + y) / (2 * (1 + y)) := by field_simp; ring
    rw [e]
    have h0 : 0 ≤ y * (2 + y) / (2 * (1 + y)) := by positivity
    refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg h0)
    rw [← sub_nonneg]
    have : 1 + y * (2 + y) / (2 * (1 + y)) + (y * (2 + y) / (2 * (1 + y))) ^ 2 / 2 - (1 + y) =
        y ^ 4 / (8 * (1 + y) ^ 2) := by field_simp; ring
    rw [this]; positivity
  · rcases eq_or_lt_of_le hy with h1 | h1
    · rw [← h1]; norm_num; positivity
    · have h2 := Real.hasSum_pow_div_log_of_abs_lt_one (x := -y) (by rw [abs_lt]; constructor <;> linarith)
      have h3 := sum_le_hasSum (Finset.range 2) (fun i _ => by
        have : 0 ≤ -y := by linarith
        positivity) h2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h3
      norm_num at h3
      rw [← Real.log_le_iff_le_exp (by linarith), abs_of_nonpos h]
      have h4 : y ^ 2 / (2 * (1 + -y)) ≤ y ^ 2 / 2 := by
        apply div_le_div_of_nonneg_left (sq_nonneg y) (by norm_num); linarith
      linarith

theorem pow_div_exp_le_factorial (p : ℕ) : (p : ℝ) ^ p * Real.exp (-p) ≤ p.factorial := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm,
    ← div_le_iff₀ (by positivity)]
  exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg p) p

/-- One decay rate in `|t| / √p` for the region near the peak and the region far away. -/
theorem abs_div_sqrt_le {p t : ℝ} (hp : 1 ≤ p) : |t| / √p ≤ t ^ 2 / (p + |t|) + 1 := by
  have hs : 1 ≤ √p := Real.one_le_sqrt.2 hp
  have hs2 : √p ^ 2 = p := Real.sq_sqrt (by linarith)
  have ht := abs_nonneg t
  rw [← sq_abs t]
  generalize |t| = x at *
  generalize √p = r at *
  subst hs2
  rw [div_add_one (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ (r - 1) * (x - r / 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (r - 1) * r ^ 2 := by have : 0 ≤ r - 1 := by linarith
                                      positivity
  nlinarith [mul_nonneg ht (by linarith : 0 ≤ r - 1)]

/-- The bound for the Gamma weight that `near_bound` uses. -/
theorem gamma_peak_le {p : ℕ} (hp : 1 ≤ p) {w ε : ℝ} (hw : 0 ≤ w) (hε : 0 ≤ ε)
    (h : 16 * ε * (p + |w - p|) ≤ 1) :
    w ^ p * Real.exp (-w) * Real.exp (ε * (w - (p + 1)) ^ 2) ≤
      p.factorial * (2 * Real.exp (-(|w - p| / √p / 4))) := by
  have hp0 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set t := w - p with ht
  have hy : -1 ≤ t / p := by rw [le_div_iff₀ (by linarith)]; linarith
  have h1 := one_add_le_exp_sub hy
  have e1 : w = p * (1 + t / p) := by rw [ht]; field_simp; ring
  have h2 : w ^ p ≤ (p : ℝ) ^ p * Real.exp (t - t ^ 2 / (2 * (p + |t|))) := by
    calc w ^ p = (p : ℝ) ^ p * (1 + t / p) ^ p := by rw [← mul_pow, ← e1]
      _ ≤ (p : ℝ) ^ p * Real.exp (t / p - (t / p) ^ 2 / (2 * (1 + |t / p|))) ^ p := by
          have : 0 ≤ 1 + t / p := by linarith
          gcongr
      _ = _ := by
          rw [← Real.exp_nat_mul, abs_div, Nat.abs_cast]
          congr 2
          field_simp
  have h3 := abs_div_sqrt_le (t := t) hp0
  have ht0 := abs_nonneg t
  have h4 : ε * t ^ 2 ≤ t ^ 2 / (p + |t|) / 16 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg t]
  have h5 : ε ≤ 1 / 16 := by nlinarith
  have e2 : w - (p + 1) = t - 1 := by rw [ht]; ring
  have h6 : -w + ε * (w - (p + 1)) ^ 2 + (t - t ^ 2 / (2 * (p + |t|))) ≤ -p + (1 / 2 - |t| / √p / 4) := by
    rw [e2]
    have e3 : t ^ 2 / (2 * (p + |t|)) = t ^ 2 / (p + |t|) / 2 := by field_simp
    have h7 : ε * (t - 1) ^ 2 ≤ 2 * (ε * t ^ 2) + 2 * ε := by nlinarith [sq_nonneg (t + 1)]
    rw [e3]
    have h8 : 0 ≤ t ^ 2 / (p + |t|) := by positivity
    have e4 : w = p + t := by rw [ht]; ring
    rw [e4]
    linarith
  calc w ^ p * Real.exp (-w) * Real.exp (ε * (w - (p + 1)) ^ 2)
      ≤ (p : ℝ) ^ p * Real.exp (t - t ^ 2 / (2 * (p + |t|))) * Real.exp (-w) *
          Real.exp (ε * (w - (p + 1)) ^ 2) := by gcongr
    _ = (p : ℝ) ^ p * Real.exp (-w + ε * (w - (p + 1)) ^ 2 + (t - t ^ 2 / (2 * (p + |t|)))) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ (p : ℝ) ^ p * Real.exp (-p + (1 / 2 - |t| / √p / 4)) := by gcongr
    _ = (p : ℝ) ^ p * Real.exp (-p) * (Real.exp (1 / 2) * Real.exp (-(|t| / √p / 4))) := by
        rw [← Real.exp_add, mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
        have h9 : Real.exp (1 / 2) ≤ 2 := by
          have h10 : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
            rw [← Real.exp_nat_mul]
            have := Real.exp_one_lt_d9
            norm_num at this ⊢
            linarith
          exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) two_ne_zero).1 h10
        have := pow_div_exp_le_factorial p
        gcongr

theorem exp_neg_le_inv_sq {z : ℝ} (hz : 0 ≤ z) : Real.exp (-(z / 4)) ≤ 12290 / (1 + z ^ 2) ^ 2 := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  have h1 := Real.pow_div_factorial_le_exp (z / 4) (by positivity) 4
  have h2 := Real.add_one_le_exp (z / 4)
  norm_num [Nat.factorial] at h1
  nlinarith [sq_nonneg (z ^ 2 - 1)]

theorem poly_le_exp {y : ℝ} (hy : 0 ≤ y) : y ^ 2 + y ≤ 136 * Real.exp (y / 8) := by
  have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ y / 8 by positivity)
  nlinarith

end SharpCriticalDimensionsStringResidues
