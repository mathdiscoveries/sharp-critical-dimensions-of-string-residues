/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.LowestCoefficient

/-!
# Where the lowest coefficient changes sign

The consequences (3.2) and (3.3) of Proposition C of the written proof. With
`E(n) = 2 k (log n + γ) + 2 + 2 (ζ(2) + ζ(3)) / log n` there is a constant `B` such that for large `n` and
`2 k log n ≤ D ≤ 2 k log n + 6` the lowest coefficient is negative if `D ≥ E(n) + B / (log n)²` and positive if
`D ≤ E(n) - B / (log n)²`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Filter Topology

/-- The main term `2 k (L + γ) + 2 + 2 (ζ(2) + ζ(3)) / L` of the critical dimension, as a function of
`L = log n`. -/
def mainTerm (k L : ℝ) : ℝ := 2 * k * (L + Real.eulerMascheroniConstant) + 2
  + 2 * ((riemannZeta 2).re + (riemannZeta 3).re) / L

theorem eventually_sq_log_le : ∀ᶠ n : ℕ in atTop, 16 * Real.log n ^ 2 ≤ n := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp tendsto_logN
  filter_upwards [h1.eventually_lt_const (show (0 : ℝ) < 1 / 16 by norm_num), eventually_ge_atTop 1]
    with n h2 h3
  have hn : (0 : ℝ) < n := by exact_mod_cast h3
  simp only [Function.comp] at h2
  rw [Real.exp_neg, Real.exp_log hn, ← div_eq_mul_inv, div_lt_iff₀ hn] at h2
  linarith

/-- The upper half of `bracket_sign`, with the error of Proposition C removed. -/
theorem bracket_neg {c H v u K Z θ δ : ℝ} (hu : 0 < u) (hK : 0 ≤ K * u ^ 2)
    (hv2 : v ≤ u) (hv0 : 0 < v) (_hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 3 / 10)
    (hZθ : Z * u * θ ≤ 13 * u ^ 2) (hH : H ≤ Z) (hZ0 : 0 ≤ Z) (hδ : |δ * (1 - θ)| ≤ u ^ 2)
    (hc : Z * u + δ + 2 * (K + 40) * u ^ 2 ≤ c) : -c * (1 - θ) + H * v + K * u ^ 2 < 0 := by
  have hu2 : 0 < u ^ 2 := by positivity
  have h1θ : 0 ≤ 1 - θ := by linarith
  have h1 := mul_le_mul_of_nonneg_right hc h1θ
  have h2 : H * v ≤ Z * u := (mul_le_mul_of_nonneg_right hH hv0.le).trans (by gcongr)
  have h3 : (K * u ^ 2 + 40 * u ^ 2) * (7 / 10) ≤ (K * u ^ 2 + 40 * u ^ 2) * (1 - θ) := by
    gcongr; linarith
  have h4 := (abs_le.1 hδ).1
  linarith [h1, h2, h3, h4]

/-- The lower half of `bracket_sign`, with the error of Proposition C removed. -/
theorem bracket_pos {c H v u K Z θ δ : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 10) (hK : 0 ≤ K * u ^ 2)
    (hv1 : u - u ^ 2 ≤ v) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 3 / 10)
    (hH0 : 0 ≤ H) (hH : Z ≤ H + 2 * u ^ 2) (hZ0 : 0 ≤ Z) (hZ4 : Z ≤ 41 / 10)
    (hδ : |δ * (1 - θ)| ≤ u ^ 2)
    (hc : c ≤ Z * u + δ - 2 * (K + 40) * u ^ 2) : 0 < -c * (1 - θ) + H * v - K * u ^ 2 := by
  have hu2 : 0 < u ^ 2 := by positivity
  have h1θ : 0 ≤ 1 - θ := by linarith
  have h1 := mul_le_mul_of_nonneg_right hc h1θ
  have h2 : H * (u - u ^ 2) ≤ H * v := by gcongr
  have h3 : (K * u ^ 2 + 40 * u ^ 2) * (7 / 10) ≤ (K * u ^ 2 + 40 * u ^ 2) * (1 - θ) := by
    gcongr; linarith
  have h4 := (abs_le.1 hδ).2
  have h5 : 0 ≤ Z * u * θ := by positivity
  have h6 : (Z - 2 * u ^ 2) * (u - u ^ 2) ≤ H * (u - u ^ 2) := by
    refine mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
  have h7 : Z * u ^ 2 ≤ 41 / 10 * u ^ 2 := by gcongr
  have h8 : 2 * u ^ 2 * (u - u ^ 2) ≤ 2 * u ^ 2 * 1 := by
    gcongr; nlinarith
  linarith [h1, h2, h3, h4, h5, h6, h7, h8]

/-- The sign of the bracket in Proposition C. All small quantities are measured by `u = 1 / log n`. -/
theorem bracket_sign {k c h₂ h₃ Z₂ Z₃ v w u K B δ : ℝ} (hk1 : 1 ≤ k) (hK : 0 ≤ K)
    (hu : 0 < u) (hu1 : u ≤ 1 / 10) (hv1 : u - u ^ 2 ≤ v) (hv2 : v ≤ u) (hw : k * w = v) (hw0 : 0 < w)
    (h20 : 0 ≤ h₂) (h22 : h₂ ≤ 2) (h30 : 0 ≤ h₃) (h32 : h₃ ≤ 2) (hZ2 : h₂ ≤ Z₂) (hZ2' : Z₂ ≤ h₂ + u ^ 2)
    (hZ3 : h₃ ≤ Z₃) (hZ3' : Z₃ ≤ h₃ + u ^ 2) (hδ : |δ| ≤ u ^ 2) (hB : B = 4 * (K + 40))
    {X : ℝ} (hX : |X - (-c * w + k * (h₂ * (1 + 3 / 2 * c) + h₃) * w ^ 2)| ≤ K * w ^ 3) :
    ((Z₂ + Z₃) * u + δ + B / 2 * u ^ 2 ≤ c → X < 0) ∧
      (c ≤ (Z₂ + Z₃) * u + δ - B / 2 * u ^ 2 → 0 < X) := by
  have hwv : w ≤ v := by rw [← hw]; exact le_mul_of_one_le_left hw0.le hk1
  have hv0 : 0 < v := hw0.trans_le hwv
  have hu3 : u ^ 2 ≤ 1 / 10 * u := by rw [sq]; gcongr
  have hθ0 : 0 ≤ 3 / 2 * h₂ * v := by positivity
  have hθ1 : 3 / 2 * h₂ * v ≤ 3 * u := by
    calc _ ≤ 3 / 2 * 2 * u := by gcongr
      _ = _ := by ring
  have hB2 : B / 2 = 2 * (K + 40) := by rw [hB]; ring
  rw [hB2]
  have hXY : |X - w * (-c * (1 - 3 / 2 * h₂ * v) + (h₂ + h₃) * v)| ≤ w * (K * u ^ 2) := by
    have e : -c * w + k * (h₂ * (1 + 3 / 2 * c) + h₃) * w ^ 2 =
        w * (-c * (1 - 3 / 2 * h₂ * v) + (h₂ + h₃) * v) := by rw [← hw]; ring
    rw [e] at hX
    refine hX.trans ?_
    have : w ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hw0.le (hwv.trans hv2) 2
    calc K * w ^ 3 = w * (K * w ^ 2) := by ring
      _ ≤ _ := by gcongr
  have hX' := abs_le.1 hXY
  generalize 3 / 2 * h₂ * v = θ at *
  have hZθ : (Z₂ + Z₃) * u * θ ≤ 13 * u ^ 2 := by
    calc (Z₂ + Z₃) * u * θ ≤ 41 / 10 * u * (3 * u) := by gcongr; linarith
      _ ≤ _ := by nlinarith [sq_nonneg u]
  have hδθ : |δ * (1 - θ)| ≤ u ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - θ)]
    calc _ ≤ u ^ 2 * 1 := by gcongr <;> linarith
      _ = _ := mul_one _
  constructor
  · intro hc
    have := mul_neg_of_pos_of_neg hw0 (bracket_neg hu (by positivity) hv2 hv0 hθ0 (by linarith)
      hZθ (by linarith) (by linarith) hδθ hc : _ + (h₂ + h₃) * v + K * u ^ 2 < 0)
    linarith [hX'.2]
  · intro hc
    have := mul_pos hw0 (bracket_pos hu hu1 (by positivity) hv1 hθ0 (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) hδθ hc : 0 < _ + (h₂ + h₃) * v - K * u ^ 2)
    linarith [hX'.1]

theorem lowest_sign (f : Family) : ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ D : ℝ,
    2 * rate f * Real.log n ≤ D → D ≤ 2 * rate f * Real.log n + 6 →
      (mainTerm (rate f) (Real.log n) + B / Real.log n ^ 2 ≤ D →
        monicResidue f n D (lowestIndex f n) < 0) ∧
      (D ≤ mainTerm (rate f) (Real.log n) - B / Real.log n ^ 2 →
        0 < monicResidue f n D (lowestIndex f n)) := by
  obtain ⟨K, hK, hexp⟩ := lowest_expansion f
  have hk := rate_mem f
  refine ⟨4 * (K + 40), ?_⟩
  filter_upwards [hexp, eventually_ge_atTop 100, tendsto_logN.eventually_ge_atTop 20,
    eventually_sq_log_le] with n h hn hL hsq D hD1 hD2
  obtain ⟨h₀, hh₀, hX⟩ := h D hD1 hD2
  have hX := hX _ _ rfl rfl
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hη := abs_le.1 (abs_powerSum_one_sub (show 4 ≤ n by omega))
  have hγ1 := Real.one_half_lt_eulerMascheroniConstant
  have hγ2 := Real.eulerMascheroniConstant_lt_two_thirds
  have h4n : (4 : ℝ) / n ≤ 1 / 25 := by rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
  have hnm : ((n - 2 : ℕ) : ℝ) = n - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have z2 := zeta_re_sub_powerSum (le_refl 2) (n - 2)
  have z3 := zeta_re_sub_powerSum (show 2 ≤ 3 by norm_num) (n - 2)
  rw [hnm] at z2 z3
  push_cast at z2 z3
  set L := Real.log n with hLdef
  set η := powerSum 1 (n - 2) with hηdef
  have hL0 : 0 < L := by linarith
  have hη0 : L ≤ η := by linarith [hη.1]
  have hη1 : η ≤ L + 1 := by linarith [hη.2]
  have hηpos : 0 < η := by linarith
  have hu2 : (L⁻¹) ^ 2 = 1 / L ^ 2 := by rw [inv_pow, one_div]
  have hsmall : 16 / (n : ℝ) ≤ (L⁻¹) ^ 2 := by
    rw [hu2, div_le_div_iff₀ hn0 (by positivity)]; linarith
  have hsmall2 : 2 / ((n : ℝ) - 2 + 1) ≤ (L⁻¹) ^ 2 := by
    refine le_trans ?_ hsmall
    rw [div_le_div_iff₀ (by linarith) hn0]; linarith
  have key := bracket_sign (k := rate f) (c := (D - 2) / 2 - rate f * η) (h₂ := powerSum 2 (n - 2))
    (h₃ := powerSum 3 (n - 2)) (Z₂ := (riemannZeta 2).re) (Z₃ := (riemannZeta 3).re) (v := η⁻¹)
    (w := (rate f * η)⁻¹) (u := L⁻¹) (K := K) (B := 4 * (K + 40))
    (δ := rate f * (L + Real.eulerMascheroniConstant - η)) hk.1 hK (by positivity)
    (by rw [inv_le_comm₀ hL0 (by norm_num)]; linarith)
    (by
      rw [hu2, inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hL0.ne' (by positivity),
        div_le_div_iff₀ (by positivity) hηpos]
      nlinarith [mul_pos hL0 hL0, mul_nonneg (mul_nonneg hL0.le (by linarith : 0 ≤ L - 1)) (sub_nonneg.2 hη1)])
    (inv_anti₀ hL0 hη0) (by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul])
    (by have := hk.1; positivity) (powerSum_nonneg _ _) (powerSum_le_two (le_refl 2) _)
    (powerSum_nonneg _ _) (powerSum_le_two (by norm_num) _) (by linarith) (by linarith) (by linarith)
    (by linarith)
    (by
      rw [abs_mul, abs_of_pos (by linarith), abs_sub_comm]
      calc _ ≤ 2 * (4 / (n : ℝ)) := by gcongr; exacts [hk.2, abs_le.2 hη]
        _ ≤ 16 / n := by rw [mul_div_assoc']; gcongr; norm_num
        _ ≤ _ := hsmall) rfl (X := h₀ * monicResidue f n D (lowestIndex f n))
    (by
      refine le_trans (le_of_eq (congrArg abs ?_)) (hX.trans (le_of_eq ?_))
      · ring
      · rw [inv_pow, div_eq_mul_inv])
  have e1 : mainTerm (rate f) L = 2 * rate f * (L + Real.eulerMascheroniConstant) + 2 +
      2 * (((riemannZeta 2).re + (riemannZeta 3).re) * L⁻¹) := by rw [mainTerm]; ring
  have e2 : 4 * (K + 40) / L ^ 2 = 4 * (K + 40) * L⁻¹ ^ 2 := by rw [hu2]; ring
  rw [e1, e2]
  constructor
  · intro hD
    have := key.1 (by linarith)
    exact (pos_iff_neg_of_mul_neg this).1 hh₀
  · intro hD
    exact (pos_iff_pos_of_mul_pos (key.2 (by linarith))).1 hh₀

end SharpCriticalDimensionsStringResidues
