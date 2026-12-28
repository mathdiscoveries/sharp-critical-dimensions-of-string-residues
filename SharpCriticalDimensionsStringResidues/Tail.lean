/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.SpinIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The size of the integrand

What replaces Lemma 2.1 and formula (2.6) of the written proof. For all large `n` and `1/2 ≤ lam ≤ k log n + 3/2`: on
`2 ≤ s ≤ n / 2` the shape times the weight times `s` is at most `n^(-k-1/4) / s²` in modulus, and the integral of
`(1 - s)` times the shape, the slow factor and the weight over `[0, 1]` is at least `n^(-k-1/20)`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial MeasureTheory intervalIntegral Filter Topology

/-- The number `k(f)` as a natural number. -/
def rateN : Family → ℕ
  | .P => 1
  | .R => 2
  | .S => 2

theorem rateN_cast (f : Family) : (rateN f : ℝ) = rate f := by cases f <;> norm_num [rateN, rate]

theorem rate_mem (f : Family) : 1 ≤ rate f ∧ rate f ≤ 2 := by cases f <;> norm_num [rate]

theorem tendsto_logN : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem rpow_eq_exp_log {n : ℕ} (hn : 1 ≤ n) (a : ℝ) : (n : ℝ) ^ a = Real.exp (a * Real.log n) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast hn), mul_comm]

/-- The estimate of `p` against the power `s^(log n + 4)`, first for `s ≤ 20`. -/
theorem prodP_tail_small : ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 2 ≤ s → s ≤ 20 →
    s ^ (Real.log n + 4) * |prodP n s| ≤ (n : ℝ) ^ (-(13 / 10) : ℝ) := by
  set A : ℝ := 4 * Real.log 20 + Real.log (21 ^ 20 * Real.exp 80) with hA
  filter_upwards [eventually_ge_atTop 22, tendsto_logN.eventually_ge_atTop (A / (6 / 1000)),
    tendsto_logN.eventually_ge_atTop 0] with n hn hL hL0 s h2 h20
  have hs : 0 < s := by linarith
  have h1 := abs_prodP_le hn hs.le h20
  have hc : (0 : ℝ) < 21 ^ 20 * Real.exp 80 := by positivity
  rw [rpow_eq_exp_log (by omega)] at h1 ⊢
  rw [Real.rpow_def_of_pos hs]
  calc _ ≤ Real.exp (Real.log s * (Real.log n + 4)) *
        (21 ^ 20 * Real.exp 80 * Real.exp (-s * Real.log n)) := by gcongr
    _ = Real.exp (Real.log s * (Real.log n + 4) + (Real.log (21 ^ 20 * Real.exp 80)
        + -s * Real.log n)) := by rw [Real.exp_add, Real.exp_add, Real.exp_log hc]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have h3 : Real.log s ≤ Real.log 20 := Real.log_le_log hs h20
        -- `log s - s ≤ log 2 - 2`
        have h4 : Real.log s - s ≤ Real.log 2 - 2 := by
          have h5 := Real.log_le_sub_one_of_pos (show 0 < s / 2 by linarith)
          rw [Real.log_div hs.ne' two_ne_zero] at h5
          linarith
        have h5 := Real.log_two_lt_d9
        have h6 : Real.log s - s ≤ -(1306 / 1000) := by linarith
        rw [div_le_iff₀ (by norm_num), hA] at hL
        have h7 := mul_le_mul_of_nonneg_right h6 hL0
        generalize Real.log (21 ^ 20 * Real.exp 80) = B at hL ⊢
        linarith

/-- The same for `s ≥ 20`. -/
theorem prodP_tail_large : ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 20 ≤ s → s ≤ n / 2 →
    s ^ (Real.log n + 4) * |prodP n s| ≤ (n : ℝ) ^ (-(13 / 10) : ℝ) := by
  have hexp : ∀ᶠ L : ℝ in atTop, (L + 4) * L + 13 / 10 * L ≤ 2 / 5 * Real.exp (L / 2) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.atTop_div_const (two_pos : (0 : ℝ) < 2))
    have h2 : ∀ᶠ L : ℝ in atTop, (L / 2) ^ 2 * Real.exp (-(L / 2)) < 1 / 100 :=
      h1.eventually_lt_const (by norm_num)
    filter_upwards [h2, eventually_ge_atTop 6] with L h3 h4
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)] at h3
    nlinarith
  filter_upwards [eventually_ge_atTop 42, tendsto_logN.eventually_ge_atTop 5,
    tendsto_logN.eventually hexp] with n hn hL hE s h20 hsn
  have hn0 : (42 : ℝ) ≤ n := by exact_mod_cast hn
  set L := Real.log n with hLdef
  have hs : 0 < s := by linarith
  set m := ⌊s⌋₊ with hm
  have hm1 : (m : ℝ) ≤ s := Nat.floor_le hs.le
  have hm2 : s ≤ m + 1 := (Nat.lt_floor_add_one s).le
  have hm20 : 20 ≤ m := Nat.le_floor (by exact_mod_cast h20)
  have hm20' : (20 : ℝ) ≤ m := by exact_mod_cast hm20
  have hN : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hmn : m ≤ n - 1 := by
    have : (m : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by rw [hN]; linarith
    exact_mod_cast this
  have h1 := abs_prodP_le_pow hmn hm1 hm2
  rw [hN] at h1
  have hq : (0 : ℝ) < m / (n - 1) := div_pos (by linarith) (by linarith)
  have hm1' : 0 < Real.log (m + 1) := Real.log_pos (by linarith)
  have hsm : Real.log s ≤ Real.log (m + 1) := Real.log_le_log hs hm2
  rw [rpow_eq_exp_log (by omega), Real.rpow_def_of_pos hs]
  calc _ ≤ Real.exp (Real.log (m + 1) * (L + 4)) * ((m : ℝ) / (n - 1)) ^ m := by gcongr
    _ = Real.exp (Real.log (m + 1) * (L + 4) + m * Real.log (m / (n - 1))) := by
        rw [Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        rw [← hLdef]
        rcases le_or_gt ((m : ℝ) ^ 2) n with hc | hc
        · -- `m ≤ √n`
          have h3 : Real.log (m / (n - 1)) ≤ Real.log 2 - L / 2 := by
            have h4 : Real.log m ≤ L / 2 := by
              have := Real.log_le_log (by positivity) hc
              rw [Real.log_pow] at this
              push_cast at this
              linarith
            have h5 : L - Real.log 2 ≤ Real.log (n - 1) := by
              rw [hLdef, ← Real.log_div (by linarith) two_ne_zero]
              exact Real.log_le_log (by linarith) (by linarith)
            rw [Real.log_div (by linarith) (by linarith)]
            linarith
          have h6 := Real.log_two_lt_d9
          have h7 : Real.log (m + 1) ≤ 16 / 100 * m := by
            have h8 := Real.log_le_sub_one_of_pos (show 0 < ((m : ℝ) + 1) / 21 by positivity)
            rw [Real.log_div (by linarith) (by norm_num)] at h8
            have h9 : Real.log 21 ≤ 31 / 10 := by
              rw [Real.log_le_iff_le_exp (by norm_num)]
              have := Real.exp_one_gt_d9
              have e : Real.exp (31 / 10) = Real.exp 1 ^ 3 * Real.exp (1 / 10) := by
                rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
              have h10 := Real.add_one_le_exp (1 / 10 : ℝ)
              have h11 : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
                pow_le_pow_left₀ (by norm_num) this.le 3
              rw [e]
              nlinarith
            linarith
          have h8 : (m : ℝ) * Real.log (m / (n - 1)) ≤ m * (Real.log 2 - L / 2) := by gcongr
          nlinarith
        · -- `m > √n`
          have h3 : Real.log (m / (n - 1)) ≤ -(2 / 5) := by
            have h4 := Real.log_le_sub_one_of_pos hq
            have h5 : (m : ℝ) / (n - 1) ≤ 3 / 5 := by
              rw [div_le_iff₀ (by linarith)]; linarith
            linarith
          have h6 : Real.exp (L / 2) ≤ m := by
            have h7 : Real.exp (L / 2) ^ 2 ≤ (m : ℝ) ^ 2 := by
              rw [← Real.exp_nat_mul]
              push_cast
              rw [mul_div_cancel₀ _ two_ne_zero, hLdef, Real.exp_log (by linarith)]
              exact hc.le
            exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by linarith) two_ne_zero).1 h7
          have h8 : Real.log (m + 1) ≤ L := Real.log_le_log (by linarith) (by linarith)
          have h9 : (m : ℝ) * Real.log (m / (n - 1)) ≤ m * -(2 / 5) := by gcongr
          nlinarith

theorem abs_shape_le (f : Family) {n : ℕ} (hn : 5 ≤ n) {s : ℝ} (h2 : 2 ≤ s) (hs : s ≤ n / 2) :
    |shape f n s| ≤ 3 * |prodP n s| ^ rateN f := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := abs_nonneg (prodP n s)
  have hPQ : |prodP n s * prodQ n s| ≤ 3 * |prodP n s| ^ 2 := by
    rw [abs_mul, pow_two, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hp
    rw [prodP_eq n (by omega), abs_mul, abs_mul]
    have h1 : 1 ≤ |1 - s| := by rw [abs_of_nonpos (by linarith)]; linarith
    have h3 : 1 / 3 ≤ |1 - s / ((n : ℝ) - 1)| := by
      refine le_trans ?_ (le_abs_self _)
      have : s / ((n : ℝ) - 1) ≤ 2 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have h4 := abs_nonneg (prodQ n s)
    have h5 : 1 / 3 ≤ |1 - s| * |1 - s / ((n : ℝ) - 1)| := by nlinarith
    nlinarith
  cases f
  · simp only [shape, rateN, pow_one]; linarith
  · exact hPQ
  · exact hPQ

theorem weight_nonneg {lam s : ℝ} {n : ℕ} (hs : 0 ≤ s) (hsn : s ≤ n) : 0 ≤ weight lam n s := by
  refine mul_nonneg (Real.rpow_nonneg hs _) (Real.rpow_nonneg ?_ _)
  rw [sub_nonneg]
  exact div_le_one_of_le₀ hsn (Nat.cast_nonneg n)

/-- Lemma 2.1 of the written proof, as a pointwise bound. -/
theorem tail_pointwise (f : Family) : ∀ᶠ n : ℕ in atTop, ∀ lam : ℝ, 1 / 2 ≤ lam →
    lam ≤ rate f * Real.log n + 3 / 2 → ∀ s : ℝ, 2 ≤ s → s ≤ n / 2 →
    s * |shape f n s| * weight lam n s ≤ (n : ℝ) ^ (-(rate f + 1 / 4)) * (s ^ 2)⁻¹ := by
  have hk := rate_mem f
  filter_upwards [prodP_tail_small, prodP_tail_large, eventually_ge_atTop 5,
    tendsto_logN.eventually_ge_atTop (20 * Real.log 3), tendsto_logN.eventually_ge_atTop 0]
    with n hS hB hn hL hL0 lam hl1 hl2 s h2 hsn
  have hs : 0 < s := by linarith
  have hn0 : (0 : ℝ) < n := by positivity
  have hU : s ^ (Real.log n + 4) * |prodP n s| ≤ (n : ℝ) ^ (-(13 / 10) : ℝ) := by
    rcases le_total s 20 with h | h
    · exact hS s h2 h
    · exact hB s h hsn
  have h1 := abs_shape_le f hn h2 hsn
  have h3 : weight lam n s ≤ s ^ (lam - 1 / 2) := by
    refine mul_le_of_le_one_right (Real.rpow_nonneg hs.le _) (Real.rpow_le_one ?_ ?_ (by linarith))
    · rw [sub_nonneg, div_le_one hn0]; linarith
    · have : 0 ≤ s / n := by positivity
      linarith
  have h4 := weight_nonneg (lam := lam) hs.le (show s ≤ n by linarith)
  have h5 : s ^ 3 * s ^ (lam - 1 / 2) ≤ (s ^ (Real.log n + 4)) ^ rateN f := by
    have e1 : (s ^ (Real.log n + 4)) ^ rateN f = s ^ ((Real.log n + 4) * rate f) := by
      rw [← rateN_cast, Real.rpow_mul hs.le, Real.rpow_natCast]
    have e2 : s ^ 3 = s ^ (3 : ℝ) := by norm_cast
    rw [e1, e2, ← Real.rpow_add hs]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    nlinarith
  have h6 : (s ^ (Real.log n + 4) * |prodP n s|) ^ rateN f ≤
      ((n : ℝ) ^ (-(13 / 10) : ℝ)) ^ rateN f := by gcongr
  have h7 : 3 * ((n : ℝ) ^ (-(13 / 10) : ℝ)) ^ rateN f ≤ (n : ℝ) ^ (-(rate f + 1 / 4)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, rateN_cast, rpow_eq_exp_log (by omega),
      rpow_eq_exp_log (by omega), ← Real.exp_log (show (0 : ℝ) < 3 by norm_num), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc s * |shape f n s| * weight lam n s * s ^ 2 = |shape f n s| * (s ^ 3 * weight lam n s) := by ring
    _ ≤ (3 * |prodP n s| ^ rateN f) * (s ^ 3 * s ^ (lam - 1 / 2)) := by gcongr
    _ ≤ (3 * |prodP n s| ^ rateN f) * (s ^ (Real.log n + 4)) ^ rateN f := by gcongr
    _ = 3 * (s ^ (Real.log n + 4) * |prodP n s|) ^ rateN f := by rw [mul_pow]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h6 (by norm_num)).trans h7

theorem continuous_shape (f : Family) (n : ℕ) : Continuous (shape f n) := by
  have h1 : Continuous (prodP n) := by unfold prodP; fun_prop
  have h2 : Continuous (prodQ n) := by unfold prodQ; fun_prop
  cases f
  · exact h1
  · exact h1.mul h2
  · exact h1.mul h2

theorem continuous_slowFactor (f : Family) (n : ℕ) : Continuous (slowFactor f n) := by
  have h1 : Continuous (quarticRatio n) := by unfold quarticRatio; fun_prop
  cases f
  · exact continuous_const
  · exact h1
  · exact h1.mul (by fun_prop)

theorem continuous_weight' {lam : ℝ} (h : 1 / 2 ≤ lam) (n : ℕ) : Continuous (weight lam n) :=
  (continuous_id.rpow_const fun _ => Or.inr (by linarith)).mul
    ((continuous_const.sub (continuous_id.div_const _)).rpow_const fun _ => Or.inr (by linarith))

theorem shape_ge (f : Family) {n : ℕ} (hn : 3 ≤ n) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (1 - s) * (n : ℝ) ^ (-(rate f * s)) ≤ shape f n s := by
  have hp := prodP_ge hn h0 h1
  have hq := prodQ_ge hn h0 h1
  have hn0 : (0 : ℝ) < n := by positivity
  have h2 : (1 - s) * (n : ℝ) ^ (-(2 * s)) ≤ prodP n s * prodQ n s := by
    calc (1 - s) * (n : ℝ) ^ (-(2 * s)) = ((1 - s) * (n : ℝ) ^ (-s)) * (n : ℝ) ^ (-s) := by
          rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; ring
      _ ≤ _ := mul_le_mul hp hq (by positivity)
          (le_trans (mul_nonneg (by linarith) (by positivity)) hp)
  cases f
  · simpa [shape, rate] using hp
  · exact h2
  · exact h2

theorem shape_nonpos (f : Family) {n : ℕ} (hn : 3 ≤ n) {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) :
    shape f n s ≤ 0 := by
  have hp := prodP_nonpos hn h1 h2
  have hq := prodQ_nonneg n h2
  cases f
  · exact hp
  · exact mul_nonpos_of_nonpos_of_nonneg hp hq
  · exact mul_nonpos_of_nonpos_of_nonneg hp hq

theorem sq_le_one_of_range {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ n) :
    (1 - 2 * s / n) ^ 2 ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 2 * s / n ≤ 2 := by rw [div_le_iff₀ hn0]; linarith
  have h2 : 0 ≤ 2 * s / n := by positivity
  nlinarith

theorem weight_lower {lam : ℝ} {n : ℕ} (hn : 2 ≤ n) (hl : 1 / 2 ≤ lam) (hln : 2 * lam + 1 ≤ n) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) : 1 / 2 * s ^ (lam - 1 / 2) ≤ weight lam n s := by
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 1 / 2 ≤ (1 - s / n) ^ (lam - 1 / 2) := by
    have h3 : s / n ≤ 1 / n := by gcongr
    have h4 : (1 : ℝ) / n ≤ 1 / 2 := by gcongr
    have h5 := one_add_mul_self_le_rpow_one_add (s := -(1 / (n : ℝ))) (by linarith)
      (p := lam + 1 / 2) (by linarith)
    calc (1 : ℝ) / 2 ≤ 1 + (lam + 1 / 2) * -(1 / n) := by
          have : (lam + 1 / 2) * (1 / n) ≤ 1 / 2 := by
            rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
          linarith
      _ ≤ (1 + -(1 / (n : ℝ))) ^ (lam + 1 / 2) := h5
      _ ≤ (1 + -(1 / (n : ℝ))) ^ (lam - 1 / 2) :=
          Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith [show 0 < 1 / (n : ℝ) by positivity])
            (by linarith)
      _ ≤ _ := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  rw [weight, mul_comm]
  exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg h0 _)

/-- This replaces (2.6) of the written proof, with a weaker lower bound that is enough. -/
theorem main_mass (f : Family) : ∀ᶠ n : ℕ in atTop, ∀ lam : ℝ, 1 / 2 ≤ lam →
    lam ≤ rate f * Real.log n + 3 / 2 → (n : ℝ) ^ (-(rate f + 1 / 20)) ≤
      ∫ s in (0 : ℝ)..1, (1 - s) * (shape f n s * slowFactor f n (1 - 2 * s / n) * weight lam n s) := by
  have hk := rate_mem f
  have hlogn : ∀ᶠ n : ℕ in atTop, 4 * Real.log n + 4 ≤ n := by
    have h1 := (Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))).bound
      (show (0 : ℝ) < 1 / 8 by norm_num)
    filter_upwards [h1, eventually_ge_atTop 8] with n h2 h3
    have h3' : (8 : ℝ) ≤ n := by exact_mod_cast h3
    simp only [Function.comp, id, Real.norm_eq_abs, Nat.abs_cast] at h2
    linarith [le_abs_self (Real.log n)]
  filter_upwards [hlogn, eventually_ge_atTop 4, tendsto_logN.eventually_ge_atTop 0,
    tendsto_logN.eventually_ge_atTop (Real.log 54000 / (1 / 40))] with n h1 hn hL0 hL lam hl1 hl2
  have hn0 : (0 : ℝ) < n := by positivity
  set F : ℝ → ℝ := fun s =>
    (1 - s) * (shape f n s * slowFactor f n (1 - 2 * s / n) * weight lam n s) with hF
  have hFc : Continuous F := (continuous_const.sub continuous_id).mul
    (((continuous_shape f n).mul ((continuous_slowFactor f n).comp (by fun_prop))).mul
      (continuous_weight' hl1 n))
  have hln : 2 * lam + 1 ≤ n := by nlinarith
  have hslow : ∀ s ∈ Set.Icc (0 : ℝ) 1, 1 / 8 ≤ slowFactor f n (1 - 2 * s / n) := fun s hs =>
    (slowFactor_bounds f hn (sq_le_one_of_range (by omega) hs.1 (by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [hs.2]))).1
  have hF0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ F s := fun s hs => by
    have h2 := hslow s hs
    have h3 := shape_ge f (show 3 ≤ n by omega) hs.1 hs.2
    have h4 : 0 ≤ (1 - s) * (n : ℝ) ^ (-(rate f * s)) :=
      mul_nonneg (by linarith [hs.2]) (by positivity)
    have h5 := weight_nonneg (lam := lam) hs.1 (show s ≤ n by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [hs.2])
    exact mul_nonneg (by linarith [hs.2]) (mul_nonneg (mul_nonneg (h4.trans h3) (by linarith)) h5)
  set c : ℝ := (n : ℝ) ^ (-(rate f * (1 + 1 / 90))) with hc
  have hc0 : 0 < c := by positivity
  have hlow : ∀ s ∈ Set.Icc (9 / 10 : ℝ) 1, (1 - s) ^ 2 * (c / 18) ≤ F s := by
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs.2⟩
    have h2 := hslow s hs'
    have h3 := shape_ge f (show 3 ≤ n by omega) hs0.le hs.2
    have h5 := weight_lower (show 2 ≤ n by omega) hl1 hln hs0.le hs.2
    have h6 : c * (9 / 10) ≤ (n : ℝ) ^ (-(rate f * s)) * s ^ (lam - 1 / 2) := by
      have h7 : s ^ (rate f * Real.log n + 1) ≤ s ^ (lam - 1 / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hs0 hs.2 (by linarith)
      have h8 : -(1 + 1 / 90) ≤ Real.log s - s := by
        have h9 := Real.one_sub_inv_le_log_of_pos hs0
        have h10 : s⁻¹ ≤ 2 - s + (1 - s) ^ 2 * (10 / 9) := by
          rw [inv_le_iff_one_le_mul₀ hs0]
          nlinarith [sq_nonneg (1 - s), hs.1, hs.2, mul_nonneg (sq_nonneg (1 - s)) (show 0 ≤ s * (10 / 9) - 1 by linarith [hs.1])]
        nlinarith [hs.1, hs.2]
      calc c * (9 / 10) ≤ Real.exp (rate f * Real.log n * (Real.log s - s)) * s := by
            refine mul_le_mul ?_ hs.1 (by norm_num) (Real.exp_pos _).le
            rw [hc, rpow_eq_exp_log (by omega)]
            refine Real.exp_le_exp.2 ?_
            have : 0 ≤ rate f * Real.log n := mul_nonneg (by linarith) hL0
            nlinarith
        _ = (n : ℝ) ^ (-(rate f * s)) * s ^ (rate f * Real.log n + 1) := by
            rw [Real.rpow_add hs0, Real.rpow_one, rpow_eq_exp_log (by omega), Real.rpow_def_of_pos hs0,
              ← mul_assoc, ← Real.exp_add]
            congr 2; ring
        _ ≤ _ := by gcongr
    have h1s : 0 ≤ 1 - s := by linarith [hs.2]
    have hnp : 0 < (n : ℝ) ^ (-(rate f * s)) := by positivity
    have hsp : 0 < s ^ (lam - 1 / 2) := Real.rpow_pos_of_pos hs0 _
    calc (1 - s) ^ 2 * (c / 18) ≤ (1 - s) ^ 2 * (c * (9 / 10) / 16) := by
          gcongr _ * ?_; linarith
      _ ≤ (1 - s) ^ 2 * (((n : ℝ) ^ (-(rate f * s)) * s ^ (lam - 1 / 2)) / 16) := by gcongr
      _ = (1 - s) * (((1 - s) * (n : ℝ) ^ (-(rate f * s))) * (1 / 8) * (1 / 2 * s ^ (lam - 1 / 2))) := by
          ring
      _ ≤ F s := by
          simp only [hF]
          have h7 : 0 ≤ shape f n s := le_trans (by positivity) h3
          gcongr
  have hsplit := integral_add_adjacent_intervals (hFc.intervalIntegrable 0 (9 / 10))
    (hFc.intervalIntegrable (9 / 10) 1) (μ := volume)
  have hI1 : 0 ≤ ∫ s in (0 : ℝ)..9 / 10, F s :=
    integral_nonneg (by norm_num) fun s hs => hF0 s ⟨hs.1, by linarith [hs.2]⟩
  have hI2 : ∫ s in (9 / 10 : ℝ)..1, (1 - s) ^ 2 * (c / 18) ≤ ∫ s in (9 / 10 : ℝ)..1, F s :=
    integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hFc.intervalIntegrable _ _) hlow
  have hI3 : ∫ s in (9 / 10 : ℝ)..1, (1 - s) ^ 2 * (c / 18) = c / 54000 := by
    rw [intervalIntegral.integral_mul_const]
    have : ∫ s in (9 / 10 : ℝ)..1, (1 - s) ^ 2 = 1 / 3000 := by
      rw [integral_comp_sub_left (fun s => s ^ 2) 1, integral_pow]; norm_num
    rw [this]; ring
  rw [← hsplit]
  refine le_trans ?_ (le_add_of_nonneg_of_le hI1 (hI3 ▸ hI2))
  rw [le_div_iff₀ (by norm_num), hc, rpow_eq_exp_log (by omega), rpow_eq_exp_log (by omega)]
  have h54 : (54000 : ℝ) = Real.exp (Real.log 54000) := (Real.exp_log (by norm_num)).symm
  rw [h54, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [div_le_iff₀ (by norm_num)] at hL
  nlinarith

end SharpCriticalDimensionsStringResidues
