/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.ExponentialSpin
public import SharpCriticalDimensionsStringResidues.NearPointwise
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The half ellipse

For a continuous `f` with `f(-z) = (-1)^J f(z)` and `ν = J + m`, the polar integral is twice the integral over the half
of the ellipse with `|θ| ≤ π / 2`. For a continuous function that is at most `K` in modulus on the other half and
inside it, the other half contributes at most `π cosh^m h K`. The two elementary integrals of the comparison follow.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Finset MeasureTheory

/-- The double integral over the half of the ellipse with `|θ| ≤ π / 2`. -/
def halfPolar (h : ℝ) (m ν : ℕ) (f : ℂ → ℂ) : ℂ :=
  ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), ∫ u in (0 : ℝ)..1, polarIntegrand h m ν f θ u

theorem ell_add_pi (h θ : ℝ) : ell h (θ + Real.pi) = -ell h θ := by
  unfold ell
  rw [show (h : ℂ) + ((θ + Real.pi : ℝ) : ℂ) * Complex.I = (h + θ * Complex.I) + Real.pi * Complex.I by
    push_cast; ring, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi, Complex.sin_pi]
  ring

/-- The parity step: the integrand has period `π` in the angle. -/
theorem polarIntegrand_add_pi (h : ℝ) (m J : ℕ) {f : ℂ → ℂ} (hf : ∀ z, f (-z) = (-1) ^ J * f z) (θ u : ℝ) :
    polarIntegrand h m (J + m) f (θ + Real.pi) u = polarIntegrand h m (J + m) f θ u := by
  unfold polarIntegrand
  have h1 : Complex.exp (-(((J + m : ℕ) : ℂ) * ((θ + Real.pi : ℝ) : ℂ)) * Complex.I) =
      (-1) ^ (J + m) * Complex.exp (-(((J + m : ℕ) : ℂ) * θ) * Complex.I) := by
    rw [show -(((J + m : ℕ) : ℂ) * ((θ + Real.pi : ℝ) : ℂ)) * Complex.I =
      ((J + m : ℕ) : ℂ) * (-(Real.pi * Complex.I)) + -(((J + m : ℕ) : ℂ) * θ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [h1, ell_add_pi, mul_neg, hf, neg_pow]
  have h2 : ((-1 : ℂ) ^ (J + m)) * (-1) ^ m * (-1) ^ J = 1 := by
    rw [mul_assoc, ← pow_add, ← pow_add, add_comm m J, ← two_mul, pow_mul]; norm_num
  linear_combination (Complex.exp (-(((J + m : ℕ) : ℂ) * θ) * Complex.I) * ell h θ ^ m *
    ((1 - u : ℂ) ^ (m - 1) * f (u * ell h θ))) * h2

theorem polar_eq_two_half (h : ℝ) (m J : ℕ) {f : ℂ → ℂ} (hc : Continuous f)
    (hf : ∀ z, f (-z) = (-1) ^ J * f z) : polar h m (J + m) f = 2 * halfPolar h m (J + m) f := by
  set g : ℝ → ℂ := fun θ => ∫ u in (0 : ℝ)..1, polarIntegrand h m (J + m) f θ u with hg
  have hcg : Continuous g := continuous_inner h m (J + m) hc
  have hp : Function.Periodic g Real.pi := by
    intro θ
    simp only [hg, polarIntegrand_add_pi h m J hf]
  have h1 := hp.intervalIntegral_add_eq (-Real.pi) (-(Real.pi / 2))
  have h2 := hp.intervalIntegral_add_eq 0 (-(Real.pi / 2))
  rw [neg_add_cancel, show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at h1
  rw [zero_add, show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at h2
  unfold polar halfPolar
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcg.intervalIntegrable (-Real.pi) 0)
    (hcg.intervalIntegrable 0 Real.pi), h1, h2]
  ring

theorem norm_polarIntegrand_le (h : ℝ) (m ν : ℕ) (f : ℂ → ℂ) (θ : ℝ) {u : ℝ} (hu : u ≤ 1) :
    ‖polarIntegrand h m ν f θ u‖ ≤ Real.cosh h ^ m * ((1 - u) ^ (m - 1) * ‖f (u * ell h θ)‖) := by
  have hu1 : ‖(1 - u : ℂ)‖ = 1 - u := by
    rw [show (1 - u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  have h2 : ‖Complex.exp (-(ν * θ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  unfold polarIntegrand
  rw [norm_mul, norm_mul, norm_mul, h2, one_mul, norm_pow, norm_pow, hu1]
  have h3 := norm_ell_le (h := h) θ
  have : 0 ≤ 1 - u := by linarith
  gcongr

/-- The contribution of the other half of the ellipse. It is used for the exponential, which is largest
there at the origin. -/
theorem norm_polar_sub_half_le {h : ℝ} (m ν : ℕ) {f : ℂ → ℂ} (hc : Continuous f) {K : ℝ}
    (hf : ∀ θ : ℝ, Real.pi / 2 ≤ |θ| → |θ| ≤ Real.pi → ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ‖f (u * ell h θ)‖ ≤ K) :
    ‖polar h m ν f - halfPolar h m ν f‖ ≤ Real.pi * (Real.cosh h ^ m * K) := by
  have hpi := Real.pi_pos
  set g : ℝ → ℂ := fun θ => ∫ u in (0 : ℝ)..1, polarIntegrand h m ν f θ u with hg
  have hcg : Continuous g := continuous_inner h m ν hc
  have h1 : ∀ θ : ℝ, Real.pi / 2 ≤ |θ| → |θ| ≤ Real.pi → ‖g θ‖ ≤ Real.cosh h ^ m * K := by
    intro θ h1 h2
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := polarIntegrand h m ν f θ) (C := Real.cosh h ^ m * K) (fun u hu => by
        rw [Set.uIoc_of_le zero_le_one] at hu
        refine (norm_polarIntegrand_le h m ν f θ hu.2).trans ?_
        have h3 := hf θ h1 h2 u hu.1.le hu.2
        have h4 : (1 - u) ^ (m - 1) ≤ 1 := pow_le_one₀ (by linarith [hu.2]) (by linarith [hu.1])
        have h5 := Real.cosh_pos h
        calc _ ≤ Real.cosh h ^ m * (1 * ‖f (u * ell h θ)‖) := by gcongr
          _ ≤ _ := by rw [one_mul]; gcongr)
    simpa using this
  have h2 : polar h m ν f - halfPolar h m ν f = (∫ θ in (-Real.pi)..(-(Real.pi / 2)), g θ) +
      ∫ θ in (Real.pi / 2)..Real.pi, g θ := by
    unfold polar halfPolar
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcg.intervalIntegrable (-Real.pi) (-(Real.pi / 2)))
      (hcg.intervalIntegrable (-(Real.pi / 2)) Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals (hcg.intervalIntegrable (-(Real.pi / 2)) (Real.pi / 2))
      (hcg.intervalIntegrable (Real.pi / 2) Real.pi)]
    ring
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := -(Real.pi / 2))
    (f := g) (C := Real.cosh h ^ m * K) fun θ hθ => by
      rw [Set.uIoc_of_le (by linarith)] at hθ
      have : |θ| = -θ := abs_of_nonpos (by linarith [hθ.2])
      exact h1 θ (by linarith [hθ.2]) (by linarith [hθ.1])
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := Real.pi / 2) (b := Real.pi)
    (f := g) (C := Real.cosh h ^ m * K) fun θ hθ => by
      rw [Set.uIoc_of_le (by linarith)] at hθ
      have : |θ| = θ := abs_of_nonneg (by linarith [hθ.1])
      exact h1 θ (by linarith [hθ.1]) (by linarith [hθ.2])
  rw [abs_of_pos (by linarith)] at h3 h4
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- The integral over the radius: the inner variable has a peak of width `√p`. -/
theorem integral_peak_le {b c d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    ∫ u in (0 : ℝ)..1, (1 + ((b * (1 - u) - c) / d) ^ 2)⁻¹ ≤ d / b * Real.pi := by
  have h1 : ∀ u : ℝ, (1 + ((b * (1 - u) - c) / d) ^ 2)⁻¹ =
      (fun x : ℝ => (1 + x ^ 2)⁻¹) ((b - c) / d - b / d * u) := by
    intro u; congr 3; ring
  simp_rw [h1]
  rw [intervalIntegral.integral_comp_sub_mul (fun x : ℝ => (1 + x ^ 2)⁻¹) (by positivity : b / d ≠ 0),
    smul_eq_mul, inv_div]
  gcongr
  rw [← integral_univ_inv_one_add_sq, intervalIntegral.integral_of_le (by
    have : 0 < b / d := by positivity
    linarith)]
  exact setIntegral_le_integral integrable_inv_one_add_sq (Filter.Eventually.of_forall fun x => by positivity)

/-- The integral over the angle. -/
theorem integral_angle_le {b : ℝ} (hb : 0 < b) :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.exp (-(b * θ ^ 2)) ≤ √(Real.pi / b) := by
  rw [← integral_gaussian, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  simp_rw [← neg_mul]
  exact setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)

end SharpCriticalDimensionsStringResidues
