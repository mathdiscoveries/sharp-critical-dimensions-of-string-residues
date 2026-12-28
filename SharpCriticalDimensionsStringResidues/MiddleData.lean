/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.SaddlePoint
public import SharpCriticalDimensionsStringResidues.ContourFormula
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The data of one middle spin

The parameters of the comparison at one level and one spin, with the inequalities between them that the
estimates use. The number `curvC` bounds the curvature and `cutK` sets the size of the near region.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Finset

/-- The constant of `curvSum_le`. -/
def curvC : ℝ := 1300000000

/-- The size of the near region, relative to the natural scales. -/
def cutK : ℝ := 1 / (64 * curvC)

/-- The data for one middle spin: the level `n`, the multiplicities `e`, the dimension `2 (p + 1) + 3`, the spin
`J`, the real point `s` of comparison and the parameter `h` of the ellipse. -/
structure MidData (n k : ℕ) (e : ℕ → ℕ) (p J : ℕ) (q s h : ℝ) : Prop where
  weight : IsWeight n k e
  q_pow : q ^ 32 = n
  log_big : 10 ^ 60 ≤ Real.log n
  q_big : 10 ^ 60 * Real.log n ^ 2 ≤ q
  p_pos : 1 ≤ p
  p_le : (p : ℝ) + 1 ≤ k * Real.log n + 4
  s_lo : -q ^ 28 ≤ s
  s_hi : s ≤ 1 - 1 / 10 ^ 4
  h_pos : 0 < h
  eq_cosh : slopeSum (n - 1) e s * n / 2 * (Real.cosh h - 1) + slopeSum (n - 1) e s * s = p + 1
  eq_sinh : slopeSum (n - 1) e s * n / 2 * Real.sinh h = (J + (p + 1) : ℕ)

namespace MidData

variable {n k p J : ℕ} {e : ℕ → ℕ} {q s h : ℝ}

theorem q_one (d : MidData n k e p J q s h) : 1 ≤ q := by
  have h1 := d.log_big
  have h2 := d.q_big
  nlinarith [sq_nonneg (Real.log n)]

theorem n_big (d : MidData n k e p J q s h) : 10 ^ 60 ≤ (n : ℝ) := by
  have h1 := d.log_big
  have h3 : Real.log n ≤ n := Real.log_le_self (Nat.cast_nonneg n)
  linarith

theorem n_ge (d : MidData n k e p J q s h) : 10 ≤ n := by
  have := d.n_big
  have h1 : (10 : ℝ) ≤ n := by linarith
  exact_mod_cast h1

theorem q_le (d : MidData n k e p J q s h) : q ≤ n := by
  rw [← d.q_pow]; exact le_self_pow₀ d.q_one (by norm_num)

theorem slope_bounds (d : MidData n k e p J q s h) :
    Real.log n / 20 ≤ slopeSum (n - 1) e s ∧ slopeSum (n - 1) e s ≤ 201 / 100 * Real.log n := by
  have := d.log_big
  exact slopeSum_order d.weight (by have := d.n_ge; omega) d.q_one d.q_pow (by linarith) d.s_lo d.s_hi

theorem slope_big (d : MidData n k e p J q s h) : 10 ^ 58 ≤ slopeSum (n - 1) e s := by
  have h1 := d.slope_bounds.1
  have h2 := d.log_big
  linarith

theorem p_le' (d : MidData n k e p J q s h) : (p : ℝ) + 1 ≤ 41 * slopeSum (n - 1) e s := by
  have h1 := d.p_le
  have h2 := d.slope_bounds.1
  have h3 := d.log_big
  have hk : (k : ℝ) ≤ 2 := by exact_mod_cast d.weight.le_two
  have : (k : ℝ) * Real.log n ≤ 2 * Real.log n := by gcongr
  linarith

theorem p_le_log (d : MidData n k e p J q s h) : (p : ℝ) + 1 ≤ 3 * Real.log n := by
  have h1 := d.p_le
  have h3 := d.log_big
  have hk : (k : ℝ) ≤ 2 := by exact_mod_cast d.weight.le_two
  have : (k : ℝ) * Real.log n ≤ 2 * Real.log n := by gcongr
  linarith

theorem curv (d : MidData n k e p J q s h) : curvSum (n - 1) e s * (1 + |s|) ≤ curvC :=
  curvSum_le d.weight d.s_hi

theorem curv_nonneg (_d : MidData n k e p J q s h) : 0 ≤ curvSum (n - 1) e s := by
  rw [curvSum]
  exact mul_nonneg (by norm_num) (sum_nonneg fun j _ => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

theorem curv_le (d : MidData n k e p J q s h) : curvSum (n - 1) e s ≤ curvC := by
  have h1 := d.curv
  have h2 := mul_nonneg d.curv_nonneg (abs_nonneg s)
  linarith

theorem T_le (d : MidData n k e p J q s h) : 1 + |s| ≤ 2 * q ^ 28 := by
  have h1 : (1 : ℝ) ≤ q ^ 28 := one_le_pow₀ d.q_one
  have h2 : |s| ≤ q ^ 28 := by
    rw [abs_le]; refine ⟨d.s_lo, d.s_hi.trans ?_⟩
    norm_num; linarith
  linarith

theorem cosh_sub_one (d : MidData n k e p J q s h) : n / 2 * (Real.cosh h - 1) ≤ 41 * (1 + |s|) := by
  have h1 := d.eq_cosh
  have h2 := d.p_le'
  have hΛ : 0 < slopeSum (n - 1) e s := by linarith [d.slope_big]
  have h3 : slopeSum (n - 1) e s * (n / 2 * (Real.cosh h - 1) + s) ≤ slopeSum (n - 1) e s * 41 := by
    linarith
  have h4 := le_of_mul_le_mul_left h3 hΛ
  have h5 := neg_abs_le s
  have h6 := abs_nonneg s
  linarith

theorem cosh_le_two (d : MidData n k e p J q s h) : Real.cosh h ≤ 2 := by
  have h1 := d.cosh_sub_one
  have h2 := d.T_le
  have hn : (0 : ℝ) < n := by linarith [d.n_big]
  have hq : 164 ≤ q := by
    have h3 := d.log_big
    have h4 := d.q_big
    nlinarith [sq_nonneg (Real.log n)]
  have h5 : 164 * q ^ 28 ≤ n := by
    rw [← d.q_pow]
    calc 164 * q ^ 28 ≤ q * q ^ 28 := by gcongr
      _ = q ^ 29 := by ring
      _ ≤ q ^ 32 := pow_le_pow_right₀ d.q_one (by norm_num)
  have h6 : (n : ℝ) * (Real.cosh h - 1) ≤ n * 1 := by linarith
  linarith [le_of_mul_le_mul_left h6 hn]

theorem sinh_sq (d : MidData n k e p J q s h) : n * Real.sinh h ^ 2 ≤ 246 * (1 + |s|) := by
  have h1 := d.cosh_sub_one
  have h2 := d.cosh_le_two
  have h3 := Real.one_le_cosh h
  have hn : (0 : ℝ) < n := by linarith [d.n_big]
  rw [Real.sinh_sq]
  have h4 : 0 ≤ n / 2 * (Real.cosh h - 1) := mul_nonneg (by positivity) (by linarith)
  nlinarith

theorem sinh_pos (d : MidData n k e p J q s h) : 0 < Real.sinh h := Real.sinh_pos_iff.2 d.h_pos

end MidData

/-- The lower bound for the value at the real point of comparison. -/
theorem wprodR_ge {N : ℕ} (hN : 1 ≤ N) {e : ℕ → ℕ} (he : ∀ j ∈ Icc 1 N, e j ≤ 2) {s : ℝ}
    (hs : s ≤ 1 - 1 / 10 ^ 4) : 1 / (10 ^ 8 * (N : ℝ) ^ 2) ≤ wprodR N e s := by
  have hs' : 1 / 10 ^ 4 ≤ 1 - s := by linarith
  have key : ∀ j : ℕ, 2 ≤ j → e j ≤ 2 → (1 - 1 / (j : ℝ)) ^ 2 ≤ (1 - s / j) ^ e j := by
    intro j hj hej
    have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have h1 : 1 / (j : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    rcases le_total s 0 with h | h
    · calc (1 - 1 / (j : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by
            have : 0 ≤ 1 / (j : ℝ) := by positivity
            linarith)
        _ ≤ _ := one_le_pow₀ (by have : s / j ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (by positivity)
                                 linarith)
    · have h2 : s / j ≤ 1 / j := by gcongr; norm_num at hs; linarith
      have h3 : 1 - s / j ≤ 1 := by have : 0 ≤ s / j := by positivity
                                    linarith
      calc (1 - 1 / (j : ℝ)) ^ 2 ≤ (1 - s / j) ^ 2 := by gcongr
        _ ≤ _ := pow_le_pow_of_le_one (by linarith) h3 hej
  induction N, hN using Nat.le_induction with
  | base =>
    have h1 : e 1 ≤ 2 := he 1 (by simp)
    simp only [wprodR, Icc_self, prod_singleton, Nat.cast_one, div_one, one_pow, mul_one]
    rcases le_total 1 (1 - s) with h | h
    · refine le_trans (by norm_num) (one_le_pow₀ h)
    · calc (1 : ℝ) / 10 ^ 8 = (1 / 10 ^ 4) ^ 2 := by norm_num
        _ ≤ (1 - s) ^ 2 := by gcongr
        _ ≤ _ := pow_le_pow_of_le_one (le_trans (by norm_num) hs') h h1
  | succ N hN ih =>
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have ih' := ih fun j hj => he j (by rw [mem_Icc] at hj ⊢; omega)
    rw [wprodR, prod_Icc_succ_top (by omega), ← wprodR]
    have h1 := key (N + 1) (by omega) (he (N + 1) (by rw [mem_Icc]; omega))
    calc 1 / (10 ^ 8 * ((N + 1 : ℕ) : ℝ) ^ 2) =
        1 / (10 ^ 8 * (N : ℝ) ^ 2) * (1 - 1 / ((N + 1 : ℕ) : ℝ)) ^ 2 := by
          push_cast; field_simp; ring
      _ ≤ _ := mul_le_mul ih' h1 (sq_nonneg _) (le_trans (by positivity) ih')

end SharpCriticalDimensionsStringResidues
