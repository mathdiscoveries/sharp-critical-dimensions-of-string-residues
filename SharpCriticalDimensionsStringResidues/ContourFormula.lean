/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.Crossing
public import SharpCriticalDimensionsStringResidues.WeightedProduct
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# An exact contour formula for the coefficients

For `D = 2 m + 3` with `m ≥ 1`, and for every real `h`, the coefficient of the monic harmonic `m_J` in a real
polynomial `f` is a positive multiple of `∫ e^(-iνθ) x^m ∫₀¹ (1 - u)^(m-1) f(u x) du dθ`, taken over the ellipse
`x = cosh (h + i θ)`, `-π ≤ θ ≤ π`, with `ν = J + m`. The double integral is defined for every `f`, and it is
additive on continuous functions. It is computed here for powers, and so for polynomials.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial Finset MeasureTheory

/-- The point `cosh (h + i θ)` of the ellipse. -/
def ell (h θ : ℝ) : ℂ := Complex.cosh (h + θ * Complex.I)

/-- The inner integrand, a function of the angle and of `u`. -/
def polarIntegrand (h : ℝ) (m ν : ℕ) (f : ℂ → ℂ) (θ u : ℝ) : ℂ :=
  Complex.exp (-(ν * θ) * Complex.I) * ell h θ ^ m * ((1 - u : ℂ) ^ (m - 1) * f (u * ell h θ))

/-- The double integral over the ellipse. -/
def polar (h : ℝ) (m ν : ℕ) (f : ℂ → ℂ) : ℂ :=
  ∫ θ in (-Real.pi)..Real.pi, ∫ u in (0 : ℝ)..1, polarIntegrand h m ν f θ u

theorem continuous_ell (h : ℝ) : Continuous (ell h) := by unfold ell; fun_prop

theorem continuous_polarIntegrand (h : ℝ) (m ν : ℕ) {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous (Function.uncurry (polarIntegrand h m ν f)) := by
  have h1 := continuous_ell h
  unfold polarIntegrand Function.uncurry
  fun_prop

theorem continuous_inner (h : ℝ) (m ν : ℕ) {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous fun θ => ∫ u in (0 : ℝ)..1, polarIntegrand h m ν f θ u :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_polarIntegrand h m ν hf) 0 1

theorem polarIntegrand_add (h : ℝ) (m ν : ℕ) (f g : ℂ → ℂ) (θ u : ℝ) :
    polarIntegrand h m ν (fun z => f z + g z) θ u =
      polarIntegrand h m ν f θ u + polarIntegrand h m ν g θ u := by
  unfold polarIntegrand; ring

theorem continuous_slice (h : ℝ) (m ν : ℕ) {f : ℂ → ℂ} (hf : Continuous f) (θ : ℝ) :
    Continuous (polarIntegrand h m ν f θ) :=
  (continuous_polarIntegrand h m ν hf).comp (by fun_prop : Continuous fun u : ℝ => (θ, u))

theorem polar_add (h : ℝ) (m ν : ℕ) {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    polar h m ν (fun z => f z + g z) = polar h m ν f + polar h m ν g := by
  unfold polar
  rw [← intervalIntegral.integral_add ((continuous_inner h m ν hf).intervalIntegrable _ _)
    ((continuous_inner h m ν hg).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [polarIntegrand_add]
  exact intervalIntegral.integral_add ((continuous_slice h m ν hf θ).intervalIntegrable _ _)
    ((continuous_slice h m ν hg θ).intervalIntegrable _ _)

theorem polar_const_mul (h : ℝ) (m ν : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    polar h m ν (fun z => c * f z) = c * polar h m ν f := by
  have e : ∀ θ u, polarIntegrand h m ν (fun z => c * f z) θ u = c * polarIntegrand h m ν f θ u := by
    intro θ u; unfold polarIntegrand; ring
  unfold polar
  simp only [e, intervalIntegral.integral_const_mul]

theorem polar_sum (h : ℝ) (m ν : ℕ) (s : Finset ℕ) (c : ℕ → ℂ) (f : ℕ → ℂ → ℂ) (hf : ∀ i, Continuous (f i)) :
    polar h m ν (fun z => ∑ i ∈ s, c i * f i z) = ∑ i ∈ s, c i * polar h m ν (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [polar, polarIntegrand]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    rw [polar_add h m ν (f := fun z => c a * f a z) (g := fun z => ∑ i ∈ s, c i * f i z)
      (continuous_const.mul (hf a))
      (continuous_finsetSum _ fun i _ => continuous_const.mul (hf i)), polar_const_mul, ih]

/-- The integral of an integer power of the point `e^(h + i θ)` over the circle. -/
theorem integral_exp_circle (c : ℤ) (h : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (c * (h + θ * Complex.I)) =
      if c = 0 then 2 * (Real.pi : ℂ) else 0 := by
  split_ifs with hc
  · subst hc
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, Complex.real_smul]
    push_cast
    ring
  · have hc' : (c : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hc) Complex.I_ne_zero
    have e : ∀ θ : ℝ, Complex.exp (c * (h + θ * Complex.I)) =
        Complex.exp (c * h) * Complex.exp ((c * Complex.I) * θ) := fun θ => by
      rw [← Complex.exp_add]; congr 1; ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc']
    have h2 : Complex.exp (c * Complex.I * (Real.pi : ℝ)) =
        Complex.exp (c * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨c, by push_cast; ring⟩
    rw [h2, sub_self, zero_div, mul_zero]

/-- The Fourier coefficient of a power of `cosh (h + i θ)`. -/
theorem integral_ell_pow (h : ℝ) (ν M : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (-(ν * θ) * Complex.I) * ell h θ ^ M =
      2 * Real.pi * Complex.exp (ν * h) / 2 ^ M *
        ∑ k ∈ range (M + 1), if 2 * k = M + ν then (M.choose k : ℂ) else 0 := by
  have e : ∀ θ : ℝ, Complex.exp (-(ν * θ) * Complex.I) * ell h θ ^ M =
      ∑ k ∈ range (M + 1), Complex.exp (ν * h) / 2 ^ M * (M.choose k : ℂ) *
        Complex.exp (((2 * (k : ℤ) - M - ν : ℤ) : ℂ) * (h + θ * Complex.I)) := by
    intro θ
    rw [ell, Complex.cosh, div_pow, add_pow, mul_div_assoc', mul_sum, sum_div]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ M := by rw [mem_range] at hk; omega
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have e1 : Complex.exp (-(ν * θ) * Complex.I) * (Complex.exp (k * (h + θ * Complex.I)) *
        Complex.exp (((M - k : ℕ) : ℂ) * -(h + θ * Complex.I)) * (M.choose k : ℂ)) =
        (Complex.exp (ν * h) * Complex.exp (((2 * (k : ℤ) - M - ν : ℤ) : ℂ) * (h + θ * Complex.I))) *
          (M.choose k : ℂ) := by
      rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      push_cast [Nat.cast_sub hk']
      ring
    rw [e1]; ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_exp_circle]
  by_cases hc : 2 * k = M + ν
  · rw [ite_eq_left hc, ite_eq_left (by omega)]; ring
  · rw [ite_eq_right hc, ite_eq_right (by omega), mul_zero, mul_zero]

theorem integral_beta_complex (a b : ℕ) : ∫ u in (0 : ℝ)..1, ((1 - u : ℂ) ^ b * (u : ℂ) ^ a) =
    ((a.factorial * b.factorial / (a + b + 1).factorial : ℝ) : ℂ) := by
  rw [← integral_pow_mul_one_sub_pow, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun u _ => ?_
  push_cast
  ring

/-- The double integral of a power. -/
theorem polar_pow (h : ℝ) {m : ℕ} (hm : 1 ≤ m) (ν q : ℕ) :
    polar h m ν (fun z => z ^ q) = ((q.factorial * (m - 1).factorial / (q + m).factorial : ℝ) : ℂ) *
      (2 * Real.pi * Complex.exp (ν * h) / 2 ^ (q + m) *
        ∑ k ∈ range (q + m + 1), if 2 * k = q + m + ν then ((q + m).choose k : ℂ) else 0) := by
  have e : ∀ θ u : ℝ, polarIntegrand h m ν (fun z => z ^ q) θ u =
      Complex.exp (-(ν * θ) * Complex.I) * ell h θ ^ (q + m) * ((1 - u : ℂ) ^ (m - 1) * (u : ℂ) ^ q) := by
    intro θ u; unfold polarIntegrand; ring
  unfold polar
  simp only [e, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const, integral_beta_complex, integral_ell_pow, mul_comm,
    show q + (m - 1) + 1 = q + m by omega]

theorem facRatio_eq (m k : ℕ) : facRatio m k = (m + k).factorial / m.factorial := by
  induction k with
  | zero => rw [facRatio_zero, Nat.add_zero]; field_simp
  | succ k ih => rw [facRatio_succ, ih, ← Nat.add_assoc, Nat.factorial_succ]; push_cast; ring

theorem evenRising_eq (a q : ℕ) : evenRising (2 * (a : ℝ) + 2) q = 2 ^ q * ((a + q).factorial / a.factorial) := by
  induction q with
  | zero => rw [evenRising_zero, Nat.add_zero]; field_simp
  | succ q ih => rw [evenRising_succ, ih, ← Nat.add_assoc, Nat.factorial_succ]; push_cast; ring

/-- The double integral of a power in terms of the coefficient of the same power. -/
theorem polar_pow_eq (h : ℝ) {m : ℕ} (hm : 1 ≤ m) (J q : ℕ) :
    polar h m (J + m) (fun z => z ^ q) =
      ((2 * Real.pi * Real.exp ((J + m : ℕ) * h) * ((m - 1).factorial * J.factorial /
        (2 ^ (J + m) * (J + m).factorial)) * monicCoeff (2 * m + 3) J (X ^ q) : ℝ) : ℂ) := by
  have hd : (3 : ℝ) ≤ 2 * m + 3 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
                                      linarith
  rw [polar_pow h hm]
  by_cases hq : ∃ p, q = J + 2 * p
  · obtain ⟨p, rfl⟩ := hq
    rw [(monicCoeff_X_pow hd (J + 2 * p) J).1 p rfl, monomialCoeff, facRatio_eq,
      show 2 * (J : ℝ) + (2 * m + 3) - 1 = 2 * ((J + m : ℕ) : ℝ) + 2 by push_cast; ring, evenRising_eq,
      sum_eq_single (J + m + p) (fun k _ hk => ite_eq_right (by omega))
        (fun hk => absurd (mem_range.2 (by omega)) hk), ite_eq_left (by omega),
      Nat.cast_choose ℂ (by omega : J + m + p ≤ J + 2 * p + m),
      show J + 2 * p + m - (J + m + p) = p by omega, show J + 2 * p + m = (J + m) + 2 * p by ring]
    push_cast
    have h1 : (((J + m + 2 * p).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h2 : (((J + m + p).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h3 : (((J + m).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h4 : ((p.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h5 : ((J.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [pow_add (2 : ℂ) (J + m) (2 * p), show (2 : ℂ) ^ (2 * p) = 2 ^ p * 2 ^ p by rw [← pow_add, two_mul]]
    field_simp
  · rw [(monicCoeff_X_pow hd q J).2 (fun p hp => hq ⟨p, hp⟩), sum_eq_zero fun k hk => ?_]
    · simp
    · rw [mem_range] at hk
      exact ite_eq_right fun hk' => hq ⟨k - (J + m), by omega⟩

/-- The contour formula for a real polynomial. -/
theorem polar_polynomial (h : ℝ) {m : ℕ} (hm : 1 ≤ m) (J : ℕ) (f : ℝ[X]) :
    polar h m (J + m) (fun z => aeval z f) =
      ((2 * Real.pi * Real.exp ((J + m : ℕ) * h) * ((m - 1).factorial * J.factorial /
        (2 ^ (J + m) * (J + m).factorial)) * monicCoeff (2 * m + 3) J f : ℝ) : ℂ) := by
  have e : ∀ z : ℂ, aeval z f = ∑ i ∈ range (f.natDegree + 1), ((f.coeff i : ℝ) : ℂ) * z ^ i := by
    intro z
    rw [aeval_eq_sum_range]
    exact sum_congr rfl fun i _ => by rw [Complex.real_smul]
  simp only [e]
  rw [polar_sum h m (J + m) _ _ (fun i z => z ^ i) (fun i => by fun_prop), monicCoeff_eq_sum]
  simp only [polar_pow_eq h hm]
  rw [mul_sum]
  push_cast
  exact sum_congr rfl fun i _ => by ring

end SharpCriticalDimensionsStringResidues
