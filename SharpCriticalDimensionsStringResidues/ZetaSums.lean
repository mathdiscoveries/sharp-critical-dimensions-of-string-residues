/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.ProductExpansion
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Partial sums, zeta values and Euler's constant

The partial sums `∑_{i ≤ m} 1 / i^p`, `p ≥ 2`, are within `2 / (m + 1)` of `ζ(p)`, and the harmonic number
`∑_{i ≤ n - 2} 1 / i` is within `4 / n` of `log n + γ` for `n ≥ 4`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Finset Filter Topology

theorem zeta_re_sub_powerSum {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    0 ≤ (riemannZeta p).re - powerSum p m ∧ (riemannZeta p).re - powerSum p m ≤ 2 / (m + 1) := by
  have hs : Summable fun i : ℕ => 1 / (i : ℝ) ^ p := Real.summable_one_div_nat_pow.2 (by omega)
  have hz : (riemannZeta p).re = ∑' i : ℕ, 1 / (i : ℝ) ^ p := by
    rw [zeta_nat_eq_tsum_of_gt_one (by omega)]
    have : (∑' i : ℕ, 1 / (i : ℂ) ^ p) = ((∑' i : ℕ, 1 / (i : ℝ) ^ p : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.ofReal_re]
  have hr : ∀ K : ℕ, ∑ i ∈ range (K + 1), 1 / (i : ℝ) ^ p = powerSum p K := fun K => by
    induction K with
    | zero => simp [powerSum]; omega
    | succ K ih => rw [sum_range_succ, ih, powerSum, powerSum, sum_Icc_succ_top (by omega)]
  have ht : Tendsto (fun K => powerSum p K) atTop (𝓝 (riemannZeta p).re) := by
    rw [hz]
    exact ((tendsto_add_atTop_iff_nat 1).2 hs.hasSum.tendsto_sum_nat).congr hr
  have hstep : ∀ K, m ≤ K → 0 ≤ powerSum p K - powerSum p m ∧
      powerSum p K - powerSum p m ≤ 2 / (m + 1) := by
    intro K hK
    have e : powerSum p K - powerSum p m = ∑ i ∈ Ioo m (K + 1), 1 / (i : ℝ) ^ p := by
      rw [sub_eq_iff_eq_add', powerSum, powerSum, ← sum_union (disjoint_left.2 fun i h1 h2 => by
        simp only [mem_Icc, mem_Ioo] at h1 h2; omega)]
      refine sum_congr ?_ fun _ _ => rfl
      ext i; simp only [mem_Icc, mem_Ioo, mem_union]; omega
    rw [e]
    refine ⟨sum_nonneg fun i _ => by positivity,
      le_trans (sum_le_sum fun i hi => ?_) (sum_Ioo_inv_sq_le (α := ℝ) m (K + 1))⟩
    have h3 : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by have := (mem_Ioo.1 hi).1; omega)
    rw [one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h3 hp)
  have ht' := ht.sub_const (powerSum p m)
  exact ⟨ge_of_tendsto ht' (eventually_atTop.2 ⟨m, fun K hK => (hstep K hK).1⟩),
    le_of_tendsto ht' (eventually_atTop.2 ⟨m, fun K hK => (hstep K hK).2⟩)⟩

/-- The harmonic number `H_{n-2}` against `log n + γ`. -/
theorem abs_powerSum_one_sub {n : ℕ} (hn : 4 ≤ n) :
    |powerSum 1 (n - 2) - (Real.log n + Real.eulerMascheroniConstant)| ≤ 4 / n := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have e : powerSum 1 (n - 2) = harmonic (n - 2) := by
    rw [harmonic_eq_sum_Icc, powerSum]; push_cast; simp
  have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant (n - 2)
  have h2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (n - 2)
  have hc : ((n - 2 : ℕ) : ℝ) = n - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [Real.eulerMascheroniSeq, hc] at h1
  rw [Real.eulerMascheroniSeq', ite_eq_right (by omega), hc] at h2
  have h3 : Real.log n - Real.log (n - 2) ≤ 4 / n := by
    rw [← Real.log_div (by linarith) (by linarith)]
    refine (Real.log_le_sub_one_of_pos (by apply div_pos <;> linarith)).trans ?_
    rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h4 : Real.log (n - 2 + 1) ≤ Real.log n := Real.log_le_log (by linarith) (by linarith)
  have h5 : (0 : ℝ) < 4 / n := by positivity
  rw [e, abs_le]
  constructor <;> linarith

end SharpCriticalDimensionsStringResidues
