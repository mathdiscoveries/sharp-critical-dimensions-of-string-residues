/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.Crossing
public import SharpCriticalDimensionsStringResidues.NearOne
public import SharpCriticalDimensionsStringResidues.Orthogonality
public import SharpCriticalDimensionsStringResidues.Profile

/-!
# The coefficients as integrals over `0 ≤ s ≤ n / 2`

Formula (2.2) of the written proof. For `n ≥ 4`, `D ≥ 4` and an allowed `J` the coefficient of spin `J` in
`f_n` is a positive multiple of the integral over `[0, n / 2]` of the product of four functions of `s`: the shape `p(s)`
(for `P_n`) or `p(s) q(s)` (for `R_n` and `S_n`), a factor between `1/8` and `1` that equals 1 at `s = 0`, the normalized
Gegenbauer polynomial at `1 - 2 s / n`, and the weight `(s (1 - s / n))^(lam - 1/2)`, where `lam = (D - 3) / 2`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial MeasureTheory intervalIntegral

/-- The shape of `f_n` in the variable `s`: `p(s)` for `P_n`, and `p(s) q(s)` for `R_n` and `S_n`. -/
def shape : Family → ℕ → ℝ → ℝ
  | .P, n, s => prodP n s
  | .R, n, s => prodP n s * prodQ n s
  | .S, n, s => prodP n s * prodQ n s

/-- The quartic `q_n(x) / q_n(1)`. -/
def quarticRatio (n : ℕ) (x : ℝ) : ℝ :=
  (quarticA n * x ^ 4 + quarticB n * x ^ 2 + quarticC n) / (quarticA n + quarticB n + quarticC n)

/-- The slowly varying factor of `f_n`, equal to 1 at `x = 1`. -/
def slowFactor : Family → ℕ → ℝ → ℝ
  | .P, _, _ => 1
  | .R, n, x => quarticRatio n x
  | .S, n, x => quarticRatio n x * ((x ^ 2 + 3) / 4)

/-- The weight `(s (1 - s / n))^(lam - 1/2)`, written as a product. -/
def weight (lam : ℝ) (n : ℕ) (s : ℝ) : ℝ := s ^ (lam - 1 / 2) * (1 - s / n) ^ (lam - 1 / 2)

theorem quarticRatio_bounds {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx : x ^ 2 ≤ 1) :
    1 / 6 ≤ quarticRatio n x ∧ quarticRatio n x ≤ 1 ∧ 1 - quarticRatio n x ≤ 2 * (1 - x ^ 2) := by
  obtain ⟨hA, hB, hC⟩ := quartic_pos (show 3 ≤ n by omega)
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < quarticA n + quarticB n + quarticC n := by positivity
  have hx0 := sq_nonneg x
  have hx4 : x ^ 4 = (x ^ 2) ^ 2 := by ring
  have hx41 : x ^ 4 ≤ 1 := by rw [hx4]; exact pow_le_one₀ hx0 hx
  have hx40 : 0 ≤ x ^ 4 := by positivity
  have hsum : quarticA n + quarticB n + quarticC n = (n : ℝ) ^ 3 - n ^ 2 := by
    unfold quarticA quarticB quarticC; field_simp; ring
  have hCl : ((n : ℝ) ^ 3 - n ^ 2) / 6 ≤ quarticC n := by
    have h1 : (n : ℝ) ^ 2 * (n - 1) / (4 * (n + 1)) ≤ n ^ 2 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg (n : ℝ)]
    have h2 : 0 ≤ (n : ℝ) ^ 4 / (16 * (n + 1)) := by positivity
    have h3 : (n : ℝ) ^ 3 ≥ 4 * n ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
    unfold quarticC
    nlinarith [sq_nonneg (n : ℝ)]
  refine ⟨?_, ?_, ?_⟩
  · rw [quarticRatio, le_div_iff₀ hs, hsum]
    have : 0 ≤ quarticA n * x ^ 4 + quarticB n * x ^ 2 := by positivity
    linarith
  · rw [quarticRatio, div_le_one hs]
    nlinarith
  · rw [quarticRatio, one_sub_div hs.ne', div_le_iff₀ hs]
    have h1 : 1 - x ^ 4 ≤ 2 * (1 - x ^ 2) := by nlinarith
    nlinarith [mul_nonneg hC.le (show 0 ≤ 1 - x ^ 2 by linarith),
      mul_nonneg hB.le (show 0 ≤ 1 - x ^ 2 by linarith),
      mul_nonneg hA.le (show 0 ≤ 2 * (1 - x ^ 2) - (1 - x ^ 4) by linarith)]

theorem slowFactor_bounds (f : Family) {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx : x ^ 2 ≤ 1) :
    1 / 8 ≤ slowFactor f n x ∧ slowFactor f n x ≤ 1 ∧ 1 - slowFactor f n x ≤ 3 * (1 - x ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := quarticRatio_bounds hn hx
  have hx0 := sq_nonneg x
  cases f
  · simp only [slowFactor]; refine ⟨by norm_num, le_rfl, by linarith⟩
  · simp only [slowFactor]; refine ⟨by linarith, h2, by linarith⟩
  · simp only [slowFactor]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem residue_profile (f : Family) {n : ℕ} (hn : 4 ≤ n) : ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ,
    (residuePoly f n).eval (1 - 2 * s / n) =
      c * (shape f n s * slowFactor f n (1 - 2 * s / n)) := by
  obtain ⟨a, ha, h1⟩ := polyP_eval_profile (show 1 ≤ n by omega)
  obtain ⟨b, hb, h2⟩ := polyA_eval_profile (show 1 ≤ n by omega)
  obtain ⟨hA, hB, hC⟩ := quartic_pos (show 3 ≤ n by omega)
  have hs : 0 < quarticA n + quarticB n + quarticC n := by positivity
  cases f
  · exact ⟨a, ha, fun s => by simp only [residuePoly, shape, slowFactor, h1, mul_one]⟩
  · refine ⟨a * b * (quarticA n + quarticB n + quarticC n), by positivity, fun s => ?_⟩
    simp only [residuePoly, shape, slowFactor, quarticRatio]
    rw [polyR_eval_eq (by omega), h1, h2]
    field_simp
  · refine ⟨a * b * (quarticA n + quarticB n + quarticC n) * 4, by positivity, fun s => ?_⟩
    simp only [residuePoly, shape, slowFactor, quarticRatio]
    rw [polyS_eval, polyR_eval_eq (by omega), h1, h2]
    field_simp

/-- (2.2) of the written proof. -/
theorem monicResidue_eq_integral (f : Family) {n : ℕ} (hn : 4 ≤ n) {D : ℝ} (hD : 4 ≤ D) {J : ℕ}
    (hJ : IsAllowed f n J) : ∃ h : ℝ, 0 < h ∧ monicResidue f n D J = h * ∫ s in (0 : ℝ)..n / 2,
      shape f n s * slowFactor f n (1 - 2 * s / n) *
        (normGeg ((D - 3) / 2) J).eval (1 - 2 * s / n) * weight ((D - 3) / 2) n s := by
  set lam := (D - 3) / 2 with hlam
  have hl : 1 / 2 ≤ lam := by rw [hlam]; linarith
  have hn0 : (0 : ℝ) < n := by positivity
  obtain ⟨h₀, hh₀, hint⟩ := integral_eq_spinCoeff hD J
  rw [← hlam] at hint
  obtain ⟨c, hc, hprof⟩ := residue_profile f hn
  have hg1 := gegenbauerOne_pos (show 0 < lam by linarith) J
  set g : ℝ → ℝ := fun x => (residuePoly f n).eval x * (gegenbauer lam J).eval x *
    (1 - x ^ 2) ^ (lam - 1 / 2) with hg
  have hgc : Continuous g := ((residuePoly f n).continuous.mul (gegenbauer lam J).continuous).mul
    (continuous_weight (by linarith))
  have heven : ∀ x, g (-x) = g x := fun x => by
    have h1 : ((-1 : ℝ)) ^ topIndex f n * (-1) ^ J = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow (Nat.even_iff.2 (by have := ((isAllowed_iff f n J).1 hJ).2; omega))
    simp only [hg]
    rw [residuePoly_eval_neg f (by omega), gegenbauer_eval_neg, neg_sq]
    linear_combination (residuePoly f n).eval x * (gegenbauer lam J).eval x *
      (1 - x ^ 2) ^ (lam - 1 / 2) * h1
  have h1 : ∫ x in (-1 : ℝ)..1, g x = 2 * ∫ x in (0 : ℝ)..1, g x := by
    rw [← integral_add_adjacent_intervals (hgc.intervalIntegrable (-1) 0)
      (hgc.intervalIntegrable 0 1)]
    have : ∫ x in (-1 : ℝ)..0, g x = ∫ x in (0 : ℝ)..1, g x := by
      have h2 := integral_comp_neg (a := 0) (b := 1) (f := g)
      rw [neg_zero] at h2
      rw [← h2]
      exact integral_congr fun x _ => heven x
    rw [this]; ring
  have h2 : ∫ s in (0 : ℝ)..n / 2, g (1 - 2 / n * s) = (2 / (n : ℝ))⁻¹ * ∫ x in (0 : ℝ)..1, g x := by
    rw [integral_comp_sub_mul g (by positivity) 1, smul_eq_mul]
    congr 2
    · field_simp; norm_num
    · ring
  have h3 : ∫ s in (0 : ℝ)..n / 2, g (1 - 2 / n * s) = (c * gegenbauerOne lam J * (4 / n) ^ (lam - 1 / 2)) *
      ∫ s in (0 : ℝ)..n / 2, shape f n s * slowFactor f n (1 - 2 * s / n) *
        (normGeg lam J).eval (1 - 2 * s / n) * weight lam n s := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (by positivity)] at hs
    have e : 1 - 2 / (n : ℝ) * s = 1 - 2 * s / n := by ring
    have hs1 : 0 ≤ 1 - s / n := by
      rw [sub_nonneg, div_le_one hn0]; linarith [hs.2]
    have e2 : 1 - (1 - 2 * s / n) ^ 2 = 4 / n * (s * (1 - s / n)) := by field_simp; ring
    beta_reduce
    simp only [hg]
    rw [e, hprof, e2, Real.mul_rpow (by positivity) (mul_nonneg hs.1 hs1), Real.mul_rpow hs.1 hs1,
      normGeg, eval_mul, eval_C, weight]
    field_simp
  have h4 := hint (residuePoly f n)
  change ∫ x in (-1 : ℝ)..1, g x = _ at h4
  have h5 : monicResidue f n D J = waveScale D J * spinCoeff D (residuePoly f n) J :=
    monicCoeff_eq (by linarith) _ _
  have h6 := waveScale_pos (show 3 < D by linarith) J
  refine ⟨waveScale D J * h₀⁻¹ * 2 * (2 / n) * (c * gegenbauerOne lam J * (4 / n) ^ (lam - 1 / 2)),
    by positivity, ?_⟩
  rw [h3] at h2
  rw [h1] at h4
  have h7 : spinCoeff D (residuePoly f n) J = h₀⁻¹ * (2 * ∫ x in (0 : ℝ)..1, g x) := by
    rw [h4]; field_simp
  have h8 : ∫ x in (0 : ℝ)..1, g x = 2 / n * ((2 / (n : ℝ))⁻¹ * ∫ x in (0 : ℝ)..1, g x) := by
    field_simp
  rw [h5, h7, h8, ← h2]
  ring

end SharpCriticalDimensionsStringResidues
