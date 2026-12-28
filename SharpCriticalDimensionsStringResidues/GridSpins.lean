/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.MiddleSpins
public import SharpCriticalDimensionsStringResidues.HighSpins
public import SharpCriticalDimensionsStringResidues.Tail
public import SharpCriticalDimensionsStringResidues.Crossing
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# All spins above the low range, for products over the grid

The theorem `grid_spins`: for all large `n`, all multiplicities `e` as in `IsWeight n k e` and all integers `m` with
`2 ≤ m ≤ k log n + 4`, the coefficient of spin `J` of `gridProd n e` in dimension `2 m + 3` is positive if
`√n log n / 40 ≤ J ≤ deg` and `J` has the parity of the degree. The saddle point argument of `MiddleSpins` covers
`J ≤ n^(15/16)`, and the recursion of `HighSpins` covers `J ≥ n^(15/16)`. This replaces Propositions B1 and B2 of the
written proof.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Finset Polynomial Filter Topology

/-- The growth conditions of the saddle point argument hold from some level on. -/
theorem eventually_scales : ∀ᶠ n : ℕ in atTop, 10 ^ 60 ≤ Real.log n ∧
    10 ^ 60 * Real.log n ^ 2 ≤ (n : ℝ) ^ (1 / 32 : ℝ) ∧ 1 ≤ n := by
  filter_upwards [tendsto_logN.eventually_ge_atTop (10 ^ 70), eventually_ge_atTop 1] with n h1 h2
  refine ⟨by linarith, ?_, h2⟩
  rw [rpow_eq_exp_log h2]
  have h3 := Real.pow_div_factorial_le_exp (1 / 32 * Real.log n) (by linarith) 3
  refine le_trans ?_ h3
  have h4 : 10 ^ 70 * Real.log n ^ 2 ≤ Real.log n * Real.log n ^ 2 := by gcongr
  have h5 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h5]
  nlinarith [sq_nonneg (Real.log n)]

theorem grid_spins : ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (e : ℕ → ℕ), IsWeight n k e → ∀ m : ℕ, 2 ≤ m →
    (m : ℝ) ≤ k * Real.log n + 4 → ∀ J : ℕ, √n * Real.log n / 40 ≤ J → J ≤ gridDeg n e →
    J % 2 = gridDeg n e % 2 → 0 < monicCoeff (2 * m + 3) J (gridProd n e) := by
  filter_upwards [eventually_scales, eventually_highScale, eventually_ge_atTop 10] with n ⟨h1, h2, h3⟩ h4 h5
  intro k e he m hm2 hm J hJ1 hJ2 hJ3
  have hk : (k : ℝ) ≤ 2 := by exact_mod_cast he.le_two
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast he.one_le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set q := (n : ℝ) ^ (1 / 32 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hn0 _
  have hq32 : q ^ 32 = n := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hqq : (n : ℝ) ^ (1 / 16 : ℝ) = q ^ 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hkL : (k : ℝ) * Real.log n ≤ 2 * Real.log n := by gcongr
  have hq1 : 1 ≤ q := by nlinarith
  have hL2 : Real.log n ≤ Real.log n ^ 2 := by nlinarith
  rcases le_total (q ^ 30) (J : ℝ) with hJ | hJ
  · have h6 := h4 m (by omega) (by linarith)
    refine high_spin_pos h6 he (by omega) (K := (gridDeg n e - J) / 2) (by omega) ?_
    rw [hqq, ← pow_mul]; exact hJ
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
    have hmq : ((p + 1 : ℕ) : ℝ) ≤ q ^ 30 := by
      have : q ≤ q ^ 30 := le_self_pow₀ hq1 (by norm_num)
      linarith
    obtain ⟨s, s1, s2, s3⟩ := exists_saddle he (by omega) hq1 hq32 (by linarith)
      (m := ((p + 1 : ℕ) : ℝ)) (ν := ((J + (p + 1) : ℕ) : ℝ)) (Nat.cast_nonneg _) hm (Nat.cast_nonneg _)
      (by push_cast; have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
          linarith) (by push_cast at hmq ⊢; linarith)
    have hΛ : 0 < slopeSum (n - 1) e s * n / 2 := by
      have := (slopeSum_order he (by omega) hq1 hq32 (by linarith) s1 s2).1
      have : 0 < slopeSum (n - 1) e s := by linarith
      positivity
    have hν : (0 : ℝ) < ((J + (p + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have d : MidData n k e p J q s (Real.arsinh (((J + (p + 1) : ℕ) : ℝ) / (slopeSum (n - 1) e s * n / 2))) :=
      { weight := he
        q_pow := hq32
        log_big := h1
        q_big := h2
        p_pos := by omega
        p_le := by push_cast at hm; exact hm
        s_lo := s1
        s_hi := s2
        h_pos := Real.arsinh_pos_iff.2 (div_pos hν hΛ)
        eq_cosh := by rw [Real.cosh_arsinh]; push_cast at s3 ⊢; exact s3
        eq_sinh := by rw [Real.sinh_arsinh]; exact mul_div_cancel₀ _ hΛ.ne' }
    exact_mod_cast d.coeff_pos hJ3

theorem gridProd_natDegree (n : ℕ) (e : ℕ → ℕ) : (gridProd n e).natDegree = gridDeg n e := by
  unfold gridProd gridDeg
  rw [natDegree_prod_of_monic _ _ fun j _ => (monic_X_sub_C _).pow _]
  refine sum_congr rfl fun j _ => ?_
  rw [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one]

theorem gridProd_eval_neg {n k : ℕ} {e : ℕ → ℕ} (he : IsWeight n k e) (x : ℝ) :
    (gridProd n e).eval (-x) = (-1) ^ gridDeg n e * (gridProd n e).eval x := by
  have h := gridProd_aeval_neg he (x : ℂ)
  have h1 : ∀ y : ℝ, aeval (y : ℂ) (gridProd n e) = (((gridProd n e).eval y : ℝ) : ℂ) := fun y => by
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
  rw [← Complex.ofReal_neg, h1, h1] at h
  exact_mod_cast h

end SharpCriticalDimensionsStringResidues
