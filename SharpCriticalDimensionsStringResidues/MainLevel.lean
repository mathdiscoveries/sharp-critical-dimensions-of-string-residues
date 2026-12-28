/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.LowestSign
public import SharpCriticalDimensionsStringResidues.LowSpins
public import SharpCriticalDimensionsStringResidues.LargeSpins

/-!
# One large level

For all large `n` there is a number `d > 3`, the critical dimension, with these properties for real `D`. For `D > 3`,
`f_n` is positive in `D` exactly when `D < d`. The lowest allowed coefficient is zero at `D = d` and negative for
`d < D ≤ 2 k log n + 6`. At `D = d` the other allowed coefficients are positive. The place of `d` follows from
`lowest_sign`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial Filter Topology

/-- Parts (a) and (b) for one family at all large levels, with an unspecified constant `B` in the error term
of part (b). -/
theorem main_level (f : Family) : ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∃ d : ℝ,
    criticalDimension f n = (d : EReal) ∧ 3 < d ∧ d ≤ 2 * rate f * Real.log n + 6 ∧
    (∀ D : ℝ, 3 < D → (IsPositiveIn f n D ↔ D < d)) ∧
    spinCoeff d (residuePoly f n) (lowestIndex f n) = 0 ∧
    (∀ J : ℕ, IsAllowed f n J → J ≠ lowestIndex f n → 0 < spinCoeff d (residuePoly f n) J) ∧
    (∀ D : ℝ, d < D → D ≤ 2 * rate f * Real.log n + 6 →
      spinCoeff D (residuePoly f n) (lowestIndex f n) < 0) ∧
    |d - mainTerm (rate f) (Real.log n)| ≤ B / Real.log n ^ 2 := by
  obtain ⟨B, hB⟩ := lowest_sign f
  refine ⟨B, ?_⟩
  set Z := 2 * ((riemannZeta 2).re + (riemannZeta 3).re) with hZ
  have t0 : Tendsto (fun n : ℕ => Z / Real.log n) atTop (𝓝 0) := tendsto_logN.const_div_atTop Z
  have t1 : Tendsto (fun n : ℕ => B / Real.log n ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_logN).const_div_atTop B
  filter_upwards [hB, low_spins f, large_spins f, tendsto_logN.eventually_ge_atTop 10, eventually_ge_atTop 4,
    t0.eventually (Ioo_mem_nhds (by norm_num : (-(1 / 10) : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 10)),
    t1.eventually (Ioo_mem_nhds (by norm_num : (-(1 / 10) : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 10))]
    with n h1 h2 h3 hL hn hz hb
  have hr := rate_mem f
  have hrL : 1 * Real.log n ≤ rate f * Real.log n := by gcongr; exact hr.1
  have hγ1 : 1 / 2 < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
  have hγ2 : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hg1 : rate f * Real.eulerMascheroniConstant ≤ 2 * (2 / 3) := by gcongr; exact hr.2
  have hg2 : 0 ≤ rate f * Real.eulerMascheroniConstant := by
    have := hr.1
    positivity
  have hmt : mainTerm (rate f) (Real.log n) = 2 * rate f * Real.log n +
      2 * (rate f * Real.eulerMascheroniConstant) + 2 + Z / Real.log n := by unfold mainTerm; ring
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨hb1, hb2⟩ := hb
  have htop : 2 ≤ topIndex f n := by cases f <;> simp only [topIndex] <;> omega
  obtain ⟨d, d1, d2, d3, d4, d5, d6, d7⟩ := crossing f (by omega) htop
    (a := 2 * rate f * Real.log n) (b := 2 * rate f * Real.log n + 6) (by linarith) (by linarith)
    ((h1 _ le_rfl (by linarith)).2 (by linarith)) ((h1 _ (by linarith) le_rfl).1 (by linarith))
    (fun D a1 a2 a3 J a4 a5 => by
      rcases le_or_gt (J : ℝ) (√n * Real.log n / 20) with h | h
      · exact h2 D a1 a2 a3 J a4 a5 h
      · exact h3 D (by linarith) a2 J a4 h)
  have hd3 : 3 < d := by linarith
  refine ⟨d, d3, hd3, d2.le, d4, d5, d6, d7, ?_⟩
  have h0 : monicResidue f n d (lowestIndex f n) = 0 := (spinCoeff_eq_zero_iff hd3 _ _).1 d5
  have h4 := h1 d d1.le d2.le
  rw [h0] at h4
  rw [abs_le]
  constructor
  · by_contra h
    exact lt_irrefl _ (h4.2 (by linarith))
  · by_contra h
    exact lt_irrefl _ (h4.1 (by linarith))

end SharpCriticalDimensionsStringResidues
