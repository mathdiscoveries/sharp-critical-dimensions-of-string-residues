/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.GammaPeak
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The near region

One inequality between real numbers: near the peak the Gamma weight times the Gaussian in the angle absorbs the
relative error `e^D - 1` of the comparison, and a factor of the order `1 / Λ` is left.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

theorem exp_sub_one_le_mul (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have := Real.add_one_le_exp (-x)
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x]

/-- The estimate in the near region. Here `t = w - p` is the distance from the peak, `y` is `Λ n (1 - cos θ)`,
and `D` is the exponent of the relative error. -/
theorem near_bound {p : ℕ} (hp : 1 ≤ p) {w ε y D G A B : ℝ} (hw : 0 ≤ w) (hε : 0 ≤ ε) (hy : 0 ≤ y)
    (h16 : 16 * ε * (p + |w - p|) ≤ 1) (hD : D ≤ ε * (w - (p + 1)) ^ 2 + G) (hG0 : 0 ≤ G)
    (hG1 : G ≤ B * (y ^ 2 + y)) (hG2 : G ≤ y / 16) (hB : 0 ≤ B) (hA : 2 * ε * p ≤ A) :
    w ^ p * Real.exp (-w) * Real.exp (-(y / 4)) * (Real.exp D - 1) ≤
      p.factorial * (24580 * (A + 136 * B) * (1 + ((w - p) / √p) ^ 2)⁻¹ * Real.exp (-(y / 16))) := by
  have hp0 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hsq : √(p : ℝ) ^ 2 = p := Real.sq_sqrt (by linarith)
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by linarith)
  set z := |w - p| / √p with hz
  have hz0 : 0 ≤ z := by positivity
  have hz2 : z ^ 2 = ((w - p) / √p) ^ 2 := by rw [hz, div_pow, div_pow, sq_abs]
  rw [← hz2]
  set E := ε * (w - (p + 1)) ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have h1 := gamma_peak_le hp hw hε h16
  have h2 := exp_neg_le_inv_sq hz0
  have hE1 : E ≤ A * (1 + z ^ 2) := by
    have h3 : (w - (p + 1)) ^ 2 ≤ 2 * p * (1 + z ^ 2) := by
      have h4 : p * z ^ 2 = (w - p) ^ 2 := by rw [hz2, div_pow, hsq]; field_simp
      nlinarith [sq_nonneg (w - p + 1)]
    calc E ≤ ε * (2 * p * (1 + z ^ 2)) := by rw [hE]; gcongr
      _ = 2 * ε * p * (1 + z ^ 2) := by ring
      _ ≤ _ := by gcongr
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  have hD1 : Real.exp D - 1 ≤ (E + G) * (Real.exp E * Real.exp (y / 16)) := by
    have h3 : Real.exp D ≤ Real.exp (E + G) := Real.exp_le_exp.2 hD
    have h4 := exp_sub_one_le_mul (E + G)
    calc Real.exp D - 1 ≤ (E + G) * Real.exp (E + G) := by linarith
      _ ≤ (E + G) * Real.exp (E + y / 16) := by gcongr
      _ = _ := by rw [Real.exp_add]
  have hy1 : Real.exp (-(y / 4)) * Real.exp (y / 16) * (E + G) ≤
      (A + 136 * B) * (1 + z ^ 2) * Real.exp (-(y / 16)) := by
    have h5 := poly_le_exp hy
    have h6 : Real.exp (-(y / 4)) * Real.exp (y / 16) = Real.exp (-(y / 16)) * Real.exp (-(y / 8)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h7 : Real.exp (-(y / 8)) * Real.exp (y / 8) = 1 := by rw [← Real.exp_add]; simp
    have h8 : Real.exp (-(y / 8)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h9 : Real.exp (-(y / 8)) * (E + G) ≤ A * (1 + z ^ 2) + 136 * B := by
      have h10 : Real.exp (-(y / 8)) * E ≤ E := mul_le_of_le_one_left hE0 h8
      have h11 : Real.exp (-(y / 8)) * G ≤ 136 * B := by
        calc Real.exp (-(y / 8)) * G ≤ Real.exp (-(y / 8)) * (B * (136 * Real.exp (y / 8))) := by
              gcongr; exact hG1.trans (by gcongr)
          _ = 136 * B * (Real.exp (-(y / 8)) * Real.exp (y / 8)) := by ring
          _ = _ := by rw [h7, mul_one]
      linarith
    have h12 : A * (1 + z ^ 2) + 136 * B ≤ (A + 136 * B) * (1 + z ^ 2) := by
      nlinarith [mul_nonneg hB (sq_nonneg z)]
    rw [h6, mul_assoc]
    calc _ ≤ Real.exp (-(y / 16)) * ((A + 136 * B) * (1 + z ^ 2)) := mul_le_mul_of_nonneg_left (h9.trans h12) (Real.exp_pos _).le
      _ = _ := by ring
  calc w ^ p * Real.exp (-w) * Real.exp (-(y / 4)) * (Real.exp D - 1)
      ≤ w ^ p * Real.exp (-w) * Real.exp (-(y / 4)) * ((E + G) * (Real.exp E * Real.exp (y / 16))) := by gcongr
    _ = (w ^ p * Real.exp (-w) * Real.exp E) * (Real.exp (-(y / 4)) * Real.exp (y / 16) * (E + G)) := by ring
    _ ≤ (p.factorial * (2 * Real.exp (-(z / 4)))) * ((A + 136 * B) * (1 + z ^ 2) * Real.exp (-(y / 16))) := by
        gcongr
    _ ≤ (p.factorial * (2 * (12290 / (1 + z ^ 2) ^ 2))) * ((A + 136 * B) * (1 + z ^ 2) * Real.exp (-(y / 16))) := by
        gcongr
    _ = _ := by field_simp; ring

/-- A quadratic lower bound for `1 - cos θ` on `[-π, π]`. -/
theorem one_sub_cos_ge {θ : ℝ} (h : |θ| ≤ Real.pi) : θ ^ 2 / 5 ≤ 1 - Real.cos θ := by
  have h1 := Real.cos_le_one_sub_mul_cos_sq h
  have h2 : 1 / 5 ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg θ)
  linarith

end SharpCriticalDimensionsStringResidues
