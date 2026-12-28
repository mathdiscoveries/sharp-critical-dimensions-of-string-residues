/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.Consequences

/-!
# The critical dimension in terms of harmonic numbers

The remark on harmonic numbers in the written proof: with `H_n = 1 + 1/2 + ⋯ + 1/n`, part (b) can be written as
`D_f(n) = 2 k H_n + 2 + 2 (ζ(2) + ζ(3)) / H_n + O(1 / (log n)²)`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Filter Topology Finset

/-- The harmonic number `H_n` against `log n + γ`. -/
theorem abs_harmonic_sub {n : ℕ} (hn : 4 ≤ n) :
    |powerSum 1 n - (Real.log n + Real.eulerMascheroniConstant)| ≤ 7 / n := by
  have h := abs_powerSum_one_sub hn
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : powerSum 1 (m + 2) = powerSum 1 m + 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 2) := by
    unfold powerSum
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
    push_cast
    rw [pow_one, pow_one]
    ring
  rw [Nat.add_sub_cancel] at h
  push_cast at h hn' ⊢
  have h2 : 1 / ((m : ℝ) + 1) ≤ 2 / ((m : ℝ) + 2) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have h3 : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  have h4 : 0 ≤ 1 / ((m : ℝ) + 2) := by positivity
  have h5 : 7 / ((m : ℝ) + 2) = 4 / ((m : ℝ) + 2) + 2 / ((m : ℝ) + 2) + 1 / ((m : ℝ) + 2) := by ring
  rw [h1]
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- Part (b) in terms of harmonic numbers, for each of the three families. -/
theorem critical_dimension_harmonic (f : Family) :
    (fun n : ℕ => (criticalDimension f n).toReal -
      (2 * rate f * powerSum 1 n + 2 + 2 * ((riemannZeta 2).re + (riemannZeta 3).re) / powerSum 1 n))
      =O[atTop] fun n : ℕ => 1 / Real.log n ^ 2 := by
  set Z := 2 * ((riemannZeta 2).re + (riemannZeta 3).re) with hZ
  have h2 : (fun n : ℕ => 2 * rate f * (Real.log n + Real.eulerMascheroniConstant - powerSum 1 n) +
      Z * (1 / Real.log n - 1 / powerSum 1 n)) =O[atTop] fun n : ℕ => 1 / Real.log n ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (28 + 2 * |Z|) ?_
    filter_upwards [eventually_ge_atTop 20, tendsto_logN.eventually_ge_atTop 1, eventually_sq_log_le]
      with n hn hL hsq
    have hn' : (20 : ℝ) ≤ n := by exact_mod_cast hn
    have h := abs_harmonic_sub (n := n) (by omega)
    have hr := rate_mem f
    have hγ1 : 1 / 2 < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
    have hγ2 : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
    have h7 : 7 / (n : ℝ) ≤ 7 / 20 := by gcongr
    have h8 : 7 / (n : ℝ) ≤ 7 * (1 / Real.log n ^ 2) := by
      rw [mul_one_div]; gcongr; linarith [sq_nonneg (Real.log n)]
    set H := powerSum 1 n
    set l := Real.log n
    have hl : 0 < l := by linarith
    rw [abs_le] at h
    have hHl : l ≤ H := by linarith [h.1]
    have hH : 0 < H := by linarith
    have a1 : |l + Real.eulerMascheroniConstant - H| ≤ 7 * (1 / l ^ 2) := by
      rw [abs_le]; constructor <;> linarith [h.1, h.2]
    have a2 : |1 / l - 1 / H| ≤ 2 * (1 / l ^ 2) := by
      have e : 1 / l - 1 / H = (H - l) / (l * H) := by field_simp
      rw [e, abs_of_nonneg (div_nonneg (by linarith) (by positivity)), mul_one_div]
      have : l ^ 2 ≤ l * H := by rw [sq]; gcongr
      gcongr
      linarith [h.2]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / l ^ 2)]
    calc _ ≤ |2 * rate f| * |l + Real.eulerMascheroniConstant - H| + |Z| * |1 / l - 1 / H| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 4 * (7 * (1 / l ^ 2)) + |Z| * (2 * (1 / l ^ 2)) := by
          have : |2 * rate f| ≤ 4 := by
            rw [abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2]
          gcongr
      _ = _ := by ring
  refine ((critical_dimension_expansion f).add h2).congr_left fun n => ?_
  ring

end SharpCriticalDimensionsStringResidues
