/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.GegenbauerODE
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The generating function of the Gegenbauer polynomials

For `lam > 0`, `-1 ≤ x ≤ 1` and `-1 < z < 1` the series `∑_J C_J^{(lam)}(x) z^J` converges to
`(1 - 2 x z + z²)^(-lam)`. By the recurrence the sum `S(z)` satisfies
`(1 - 2 x z + z²) S'(z) = 2 lam (x - z) S(z)`, so `(1 - 2 x z + z²)^lam S(z)` is constant.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial Filter Topology

theorem summable_majorant {lam : ℝ} (h : 0 < lam) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Summable fun J : ℕ => ((J : ℝ) + 1) * (gegenbauerOne lam J * r ^ J) := by
  refine summable_of_ratio_test_tendsto_lt_one hr1 (Eventually.of_forall fun J => ?_) ?_
  · have := gegenbauerOne_pos h J
    positivity
  have h1 := tendsto_add_mul_div_add_mul_atTop_nhds (𝕜 := ℝ) 2 1 1 one_ne_zero
  have h2 := tendsto_add_mul_div_add_mul_atTop_nhds (𝕜 := ℝ) (2 * lam) 1 1 one_ne_zero
  have h3 := (h1.mul h2).mul_const r
  rw [div_one, one_mul, one_mul] at h3
  refine h3.congr fun J => ?_
  have h4 := gegenbauerOne_pos h J
  have h5 : (0 : ℝ) < 2 * lam + J := by positivity
  rw [Real.norm_of_nonneg (by have := gegenbauerOne_pos h (J + 1); positivity),
    Real.norm_of_nonneg (by positivity), gegenbauerOne_succ]
  push_cast
  field_simp
  ring

/-- The generating function of the Gegenbauer polynomials: for `lam > 0`, `-1 ≤ x ≤ 1` and
`-1 < z < 1`, the series `∑_J C_J^{(lam)}(x) z^J` converges to `(1 - 2 x z + z²)^(-lam)`. -/
theorem gegenbauer_generating_function (lam : ℝ) (hlam : 0 < lam) (x : ℝ) (hx : |x| ≤ 1) (z : ℝ)
    (hz : |z| < 1) :
    HasSum (fun J : ℕ => (gegenbauer lam J).eval x * z ^ J) ((1 - 2 * x * z + z ^ 2) ^ (-lam)) := by
  set c : ℕ → ℝ := fun J => (gegenbauer lam J).eval x with hc
  obtain ⟨r, hzr, hr1⟩ := exists_between hz
  have hr0 : 0 < r := (abs_nonneg z).trans_lt hzr
  have hcb : ∀ J, |c J| ≤ gegenbauerOne lam J := fun J => abs_gegenbauer_le hlam J hx
  have hu := summable_majorant hlam hr0 hr1
  have hsum : ∀ y : ℝ, |y| ≤ r → Summable fun J => c J * y ^ J := by
    intro y hy
    refine Summable.of_norm_bounded hu fun J => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have h1 : |c J| * |y| ^ J ≤ gegenbauerOne lam J * r ^ J :=
      mul_le_mul (hcb J) (pow_le_pow_left₀ (abs_nonneg y) hy J) (by positivity)
        (gegenbauerOne_pos hlam J).le
    have h2 : 0 ≤ gegenbauerOne lam J * r ^ J := by
      have := gegenbauerOne_pos hlam J
      positivity
    have h3 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    nlinarith
  have hbd : ∀ (J : ℕ) (y : ℝ), |y| ≤ r →
      ‖c J * ((J : ℝ) * y ^ (J - 1))‖ ≤ 1 / r * (((J : ℝ) + 1) * (gegenbauerOne lam J * r ^ J)) := by
    intro J y hy
    have h0 := gegenbauerOne_pos hlam J
    rcases J with _ | J
    · simp
      positivity
    · rw [Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      have h1 : |c (J + 1)| * (((J + 1 : ℕ) : ℝ) * |y| ^ J) ≤
          gegenbauerOne lam (J + 1) * (((J + 1 : ℕ) : ℝ) * r ^ J) :=
        mul_le_mul (hcb _) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy J)
          (Nat.cast_nonneg _)) (by positivity) h0.le
      refine h1.trans ?_
      have e : 1 / r * ((((J + 1 : ℕ) : ℝ) + 1) * (gegenbauerOne lam (J + 1) * r ^ (J + 1))) =
          gegenbauerOne lam (J + 1) * ((((J + 1 : ℕ) : ℝ) + 1) * r ^ J) := by
        rw [pow_succ]; field_simp
      rw [e]
      gcongr
      linarith
  set S : ℝ → ℝ := fun y => ∑' J, c J * y ^ J with hS
  set S' : ℝ → ℝ := fun y => ∑' J : ℕ, c J * ((J : ℝ) * y ^ (J - 1)) with hS'
  have hball : ∀ y ∈ Metric.ball (0 : ℝ) r, |y| ≤ r := fun y hy => by
    rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le
  have hder : ∀ y ∈ Metric.ball (0 : ℝ) r, HasDerivAt S (S' y) y := fun y hy =>
    hasDerivAt_tsum_of_isPreconnected (hu.mul_left (1 / r)) Metric.isOpen_ball
      (convex_ball (0 : ℝ) r).isPreconnected
      (fun J y _ => (hasDerivAt_pow J y).const_mul (c J)) (fun J y hy => hbd J y (hball y hy))
      (Metric.mem_ball_self hr0) (hsum 0 (by simpa using hr0.le)) hy
  -- the differential equation of the sum
  have hrec : ∀ J : ℕ, ((J : ℝ) + 2) * c (J + 2) =
      2 * ((J : ℝ) + 1 + lam) * x * c (J + 1) - ((J : ℝ) + 2 * lam) * c J := fun J => by
    have := congrArg (eval x) (gegenbauer_rec lam J)
    simpa using this
  have hode : ∀ y ∈ Metric.ball (0 : ℝ) r, (1 - 2 * x * y + y ^ 2) * S' y =
      2 * lam * (x - y) * S y := by
    intro y hy
    have hy' := hball y hy
    have s1 := hsum y hy'
    have s2 : Summable fun J : ℕ => c J * ((J : ℝ) * y ^ (J - 1)) :=
      Summable.of_norm_bounded (hu.mul_left (1 / r)) fun J => hbd J y hy'
    have s2' : Summable fun J : ℕ => c (J + 1) * (((J : ℝ) + 1) * y ^ J) := by
      refine ((summable_nat_add_iff 1).2 s2).congr fun J => ?_
      rw [Nat.add_sub_cancel]; push_cast; ring
    have s3 : Summable fun J : ℕ => (J : ℝ) * c J * y ^ J := by
      refine (s2.mul_right y).congr fun J => ?_
      rcases J with _ | J
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]; ring
    have e1 : S' y = ∑' J : ℕ, c (J + 1) * (((J : ℝ) + 1) * y ^ J) := by
      rw [hS']
      beta_reduce
      rw [s2.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
      push_cast
      rfl
    have e2 : y * S' y = ∑' J : ℕ, (J : ℝ) * c J * y ^ J := by
      rw [hS', ← tsum_mul_left]
      refine tsum_congr fun J => ?_
      rcases J with _ | J
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]; ring
    have s1' := (summable_nat_add_iff 1).2 s1
    have s3' := (summable_nat_add_iff 1).2 s3
    have key : ∑' J : ℕ, c (J + 1 + 1) * ((((J + 1 : ℕ) : ℝ) + 1) * y ^ (J + 1)) =
        2 * x * ∑' J : ℕ, ((J + 1 : ℕ) : ℝ) * c (J + 1) * y ^ (J + 1)
          + 2 * lam * x * ∑' J : ℕ, c (J + 1) * y ^ (J + 1)
          - y * ∑' J : ℕ, (J : ℝ) * c J * y ^ J - 2 * lam * y * ∑' J : ℕ, c J * y ^ J := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← (s3'.mul_left _).tsum_add (s1'.mul_left _),
        ← ((s3'.mul_left _).add (s1'.mul_left _)).tsum_sub (s3.mul_left _),
        ← (((s3'.mul_left _).add (s1'.mul_left _)).sub (s3.mul_left _)).tsum_sub (s1.mul_left _)]
      refine tsum_congr fun J => ?_
      rw [pow_succ]
      push_cast
      linear_combination (y ^ J * y) * hrec J
    have g1 := s2'.tsum_eq_zero_add
    have g2 := s3.tsum_eq_zero_add
    have g3 := s1.tsum_eq_zero_add
    rw [← e1] at g1
    rw [← e2] at g2
    have hc0 : c 0 = 1 := by simp [hc, gegenbauer]
    have hc1 : c 1 = 2 * lam * x := by simp [hc, gegenbauer]
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, hc0, hc1] at g1 g2 g3
    rw [key, ← e2] at g1
    change S y = _ at g3
    change S' y = 2 * lam * x + (_ - y * (y * S' y) - 2 * lam * y * S y) at g1
    linear_combination g1 - 2 * x * g2 - 2 * lam * x * g3
  have hw : ∀ y ∈ Metric.ball (0 : ℝ) r, 0 < 1 - 2 * x * y + y ^ 2 := by
    intro y hy
    have hy' := hball y hy
    have h1 : x * y ≤ |y| := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg y) hx)
    have h2 : 0 < (1 - |y|) ^ 2 := by
      have : 0 < 1 - |y| := by linarith
      positivity
    nlinarith [sq_abs y]
  have hg : ∀ y ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun y => S y * (1 - 2 * x * y + y ^ 2) ^ lam) 0 y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => 1 - 2 * x * y + y ^ 2) (2 * y - 2 * x) y := by
      have := (((hasDerivAt_id y).const_mul (2 * x)).const_sub 1).add (hasDerivAt_pow 2 y)
      refine this.congr_deriv ?_
      simp; ring
    refine ((hder y hy).mul (h1.rpow_const (p := lam) (Or.inl (hw y hy).ne'))).congr_deriv ?_
    have h2 : (1 - 2 * x * y + y ^ 2) ^ lam =
        (1 - 2 * x * y + y ^ 2) ^ (lam - 1) * (1 - 2 * x * y + y ^ 2) := by
      rw [← Real.rpow_add_one (hw y hy).ne', sub_add_cancel]
    rw [h2]
    linear_combination (1 - 2 * x * y + y ^ 2) ^ (lam - 1) * hode y hy
  have hzb : z ∈ Metric.ball (0 : ℝ) r := by rw [Metric.mem_ball, dist_zero_right]; exact hzr
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℝ) r).isPreconnected
    (fun y hy => (hg y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hg y hy).deriv)
    hzb (Metric.mem_ball_self hr0)
  have hS0 : S 0 = 1 := by
    simp only [hS]
    rw [tsum_eq_single 0 fun J hJ => by simp [hJ]]
    simp [hc, gegenbauer]
  simp only [hS0, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, Real.one_rpow, mul_one] at hconst
  have hval : S z = (1 - 2 * x * z + z ^ 2) ^ (-lam) := by
    rw [Real.rpow_neg (hw z hzb).le]
    exact eq_inv_of_mul_eq_one_left hconst
  rw [← hval]
  exact (hsum z hzr.le).hasSum

end SharpCriticalDimensionsStringResidues
