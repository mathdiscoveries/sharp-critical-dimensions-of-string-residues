/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.LowestIntegral

/-!
# The lowest coefficient

Proposition C of the written proof. Write `M = k H_{n-2}` with the harmonic number `H_{n-2}`, and
`(D - 2) / 2 = M + c`. For large `n`, uniformly for `2 k log n ≤ D ≤ 2 k log n + 6`, the coefficient of the lowest
allowed spin is a positive multiple of `-c / M + k (Z₂ (1 + 3 c / 2) + Z₃) / M² + O(1 / M³)`, where
`Z₂` and `Z₃` are the partial sums up to `n - 2` of `∑ 1 / i²` and `∑ 1 / i³`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial MeasureTheory Filter Topology Set

/-- The integral over `[0, 2]` against the Gamma density, for an integrand with a known expansion. -/
theorem abs_integral_sub_le {a M K e b₃ b₄ b₅ : ℝ} (ha : 0 < a) (hM : 0 < M) (hK : 0 ≤ K) (he : 0 ≤ e)
    (h3 : |b₃| ≤ K) (h4 : |b₄| ≤ K) (h5 : |b₅| ≤ K) {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 2))
    (hFb : ∀ s ∈ Icc (0 : ℝ) 2, |F s - ((1 - s) + b₃ * (1 - s) ^ 3 + b₄ * (1 - s) ^ 4
      + b₅ * (1 - s) ^ 5)| ≤ K * (1 - s) ^ 6 + e)
    (hi : IntegrableOn (fun s => ((1 - s) + b₃ * (1 - s) ^ 3 + b₄ * (1 - s) ^ 4 + b₅ * (1 - s) ^ 5) *
      gammaWeight a M s) (Ioi 0))
    (hi6 : IntegrableOn (fun s => (1 - s) ^ 6 * gammaWeight a M s) (Ioi 0)) :
    |(∫ s in Ioc (0 : ℝ) 2, F s * gammaWeight a M s) -
      ∫ s in Ioi (0 : ℝ), ((1 - s) + b₃ * (1 - s) ^ 3 + b₄ * (1 - s) ^ 4 + b₅ * (1 - s) ^ 5) *
        gammaWeight a M s| ≤
      (1 + 3 * K) * (∫ s in Ioi (0 : ℝ), (1 - s) ^ 6 * gammaWeight a M s) + e * gammaMass a M := by
  set P : ℝ → ℝ := fun s => (1 - s) + b₃ * (1 - s) ^ 3 + b₄ * (1 - s) ^ 4 + b₅ * (1 - s) ^ 5 with hP
  have hw0 : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ gammaWeight a M s := fun s hs =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le
  have hiw := integrableOn_pow_gammaWeight ha hM 0
  have hmass := integral_pow_gammaWeight ha hM 0
  simp only [pow_zero, one_mul, Finset.range_zero, Finset.prod_empty, div_one, mul_one] at hiw hmass
  have hsub : Ioc (0 : ℝ) 2 ⊆ Ioi 0 := fun s hs => hs.1
  have hFi : IntegrableOn (fun s => F s * gammaWeight a M s) (Ioc 0 2) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
    refine Integrable.bdd_mul (c := C) (hiw.mono_set hsub)
      ((hF.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun s hs => hC s (Ioc_subset_Icc_self hs))
  have e1 : ∫ s in Ioc (0 : ℝ) 2, F s * gammaWeight a M s =
      ∫ s in Ioi (0 : ℝ), (Ioc (0 : ℝ) 2).indicator (fun s => F s * gammaWeight a M s) s := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 hsub]
  have hFi' : IntegrableOn ((Ioc (0 : ℝ) 2).indicator fun s => F s * gammaWeight a M s) (Ioi 0) :=
    (hFi.integrable_indicator measurableSet_Ioc).integrableOn
  rw [e1, ← integral_sub hFi' hi, ← hmass, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi6.const_mul _) (hiw.const_mul _), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hi6.const_mul _).add (hiw.const_mul _)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
  have hs0 : 0 < s := hs
  have hw := hw0 s hs
  have h6 : 0 ≤ (1 - s) ^ 6 := by positivity
  rw [Real.norm_eq_abs]
  rw [show (1 + 3 * K) * ((1 - s) ^ 6 * gammaWeight a M s) + e * gammaWeight a M s =
    ((1 + 3 * K) * (1 - s) ^ 6 + e) * gammaWeight a M s by ring]
  by_cases h2 : s ≤ 2
  · rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) 2 from ⟨hs0, h2⟩), ← sub_mul, abs_mul,
      abs_of_nonneg hw]
    refine mul_le_mul_of_nonneg_right ((hFb s ⟨hs0.le, h2⟩).trans ?_) hw
    nlinarith
  · rw [indicator_of_notMem (fun h => h2 h.2), zero_sub, abs_neg, abs_mul, abs_of_nonneg hw]
    refine mul_le_mul_of_nonneg_right ?_ hw
    rw [not_le] at h2
    have hz : 1 ≤ |1 - s| := by rw [abs_of_neg (by linarith)]; linarith
    have hz6 : |1 - s| ^ 6 = (1 - s) ^ 6 := by
      rw [← abs_pow, abs_of_nonneg h6]
    have hp : ∀ (b : ℝ) (j : ℕ), |b| ≤ K → j ≤ 6 → |b * (1 - s) ^ j| ≤ K * (1 - s) ^ 6 :=
      fun b j hb hj => by
        rw [abs_mul, abs_pow, ← hz6]
        gcongr
    have hp1 : |1 - s| ≤ (1 - s) ^ 6 := by
      rw [← hz6]; exact le_self_pow₀ hz (by norm_num)
    have q1 := abs_le.1 (hp b₃ 3 h3 (by norm_num))
    have q2 := abs_le.1 (hp b₄ 4 h4 (by norm_num))
    have q3 := abs_le.1 (hp b₅ 5 h5 (by norm_num))
    have q4 := abs_le.1 hp1
    rw [abs_le]
    constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]

/-- The integrand of the lowest coefficient on `(0, 2]`, with the factors of Proposition C. -/
theorem lowest_integrand (f : Family) {n : ℕ} (hn : 4 ≤ n) {lam s : ℝ} (hl : 0 < lam)
    (h0 : 0 < s) (h2 : s ≤ 2) :
    shape f n s * slowFactor f n (1 - 2 * s / n) * (normGeg lam (lowestIndex f n)).eval (1 - 2 * s / n) *
      weight lam n s = frontConst f n * Real.exp (rate f * powerSum 1 (n - 2)) *
        (((1 - s) * expProd (n - 2) (1 - s) ^ rateN f * slowTotal f n lam s) *
          gammaWeight (lam + 1 / 2) (rate f * powerSum 1 (n - 2)) s) := by
  have h := shape_factor f hn (z := 1 - s) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [sub_sub_cancel] at h
  rw [h, normGeg_low hl (lowestIndex_le_one f n), weight, slowTotal, gammaWeight,
    show lam + 1 / 2 - 1 = lam - 1 / 2 by ring,
    show rate f * powerSum 1 (n - 2) * (1 - s) = rate f * powerSum 1 (n - 2)
      + -(rate f * powerSum 1 (n - 2) * s) by ring, Real.exp_add]
  ring

theorem frontConst_ge (f : Family) {n : ℕ} (hn : 4 ≤ n) : (n : ℝ) ^ (-rate f) ≤ frontConst f n := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h2 : (n : ℝ) ^ (-2 : ℝ) ≤ 1 / (((n : ℝ) - 1) * (n - 2)) := by
    rw [Real.rpow_neg hn0.le, ← one_div, show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 by norm_cast]
    exact one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith)) (by nlinarith)
  cases f
  · simp only [rate, frontConst]
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · exact h2
  · exact h2

/-- The bounded factor of the integrand on `[0, 2]`. -/
def lowFactor (f : Family) (n : ℕ) (lam s : ℝ) : ℝ :=
  (1 - s) * expProd (n - 2) (1 - s) ^ rateN f * slowTotal f n lam s

theorem continuousOn_lowFactor (f : Family) {n : ℕ} (hn : 4 ≤ n) {lam : ℝ} (hl : 1 / 2 ≤ lam) :
    ContinuousOn (lowFactor f n lam) (Icc 0 2) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : ∀ s ∈ Icc (0 : ℝ) 2, 0 < 1 + (1 - s) / ((n : ℝ) - 2) := fun s hs => by
    have : -1 < (1 - s) / ((n : ℝ) - 2) := by
      rw [lt_div_iff₀ (by linarith)]; linarith [hs.2]
    linarith
  have c1 : ContinuousOn (fun s : ℝ => lastFactor f n (1 - s)) (Icc 0 2) := by
    have : ContinuousOn (fun s : ℝ => (1 + (1 - s) / ((n : ℝ) - 2))⁻¹) (Icc 0 2) :=
      ContinuousOn.inv₀ (by fun_prop) fun s hs => (hsn s hs).ne'
    cases f
    · exact continuousOn_const
    · exact this
    · exact this
  have c2 : Continuous fun s : ℝ => (1 - s) * expProd (n - 2) (1 - s) ^ rateN f := by
    unfold expProd; fun_prop
  have c3 : Continuous fun s : ℝ => slowFactor f n (1 - 2 * s / n) :=
    (continuous_slowFactor f n).comp (by fun_prop)
  have c4 : Continuous fun s : ℝ => (1 - s / (n : ℝ)) ^ (lam - 1 / 2) :=
    (continuous_const.sub (continuous_id.div_const _)).rpow_const fun _ => Or.inr (by linarith)
  have c5 : Continuous fun s : ℝ => (1 - 2 * s / (n : ℝ)) ^ lowestIndex f n := by fun_prop
  exact c2.continuousOn.mul (((c1.mul c3.continuousOn).mul c5.continuousOn).mul c4.continuousOn)

theorem lowFactor_expansion {f : Family} {n : ℕ} {lam K B ε b₃ b₄ q s : ℝ} (hKB : K ≤ B)
    (hs : s ∈ Icc (0 : ℝ) 2) (hslow : |slowTotal f n lam s - 1| ≤ ε)
    (hq : ∀ z : ℝ, |z| ≤ 1 → |expProd (n - 2) z ^ rateN f - (1 + b₃ * z ^ 2 + b₄ * z ^ 3
      + q * z ^ 4)| ≤ K * |z| ^ 5) :
    |lowFactor f n lam s - ((1 - s) + b₃ * (1 - s) ^ 3 + b₄ * (1 - s) ^ 4 + q * (1 - s) ^ 5)| ≤
      B * (1 - s) ^ 6 + ε := by
  have hz : |1 - s| ≤ 1 := abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h1 := hq (1 - s) hz
  have h2 := expProd_bounds (n - 2) (abs_le.1 hz).1
  have h3 : |expProd (n - 2) (1 - s) ^ rateN f| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg h2.1 _)]; exact pow_le_one₀ h2.1 h2.2
  have e1 : lowFactor f n lam s - ((1 - s) + b₃ * (1 - s) ^ 3 + b₄ * (1 - s) ^ 4 + q * (1 - s) ^ 5) =
      (1 - s) * (expProd (n - 2) (1 - s) ^ rateN f - (1 + b₃ * (1 - s) ^ 2
        + b₄ * (1 - s) ^ 3 + q * (1 - s) ^ 4)) +
      (1 - s) * expProd (n - 2) (1 - s) ^ rateN f * (slowTotal f n lam s - 1) := by
    rw [lowFactor]; ring
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    have e2 : (1 - s) ^ 6 = |1 - s| ^ 6 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [e2]
    calc |1 - s| * _ ≤ |1 - s| * (K * |1 - s| ^ 5) := by gcongr
      _ = K * |1 - s| ^ 6 := by ring
      _ ≤ _ := by gcongr
  · rw [abs_mul, abs_mul]
    calc _ ≤ 1 * 1 * ε := by gcongr
      _ = _ := by ring

/-- The part of the integral over `s ≥ 2`. -/
theorem abs_tail_integral_le (f : Family) {n : ℕ} (hn : 4 ≤ n) {lam : ℝ} (hl : 1 / 2 ≤ lam)
    (htail : ∀ s : ℝ, 2 ≤ s → s ≤ n / 2 →
      s * |shape f n s| * weight lam n s ≤ (n : ℝ) ^ (-(rate f + 1 / 4)) * (s ^ 2)⁻¹) :
    |∫ s in (2 : ℝ)..n / 2, shape f n s * slowFactor f n (1 - 2 * s / n) *
      (normGeg lam (lowestIndex f n)).eval (1 - 2 * s / n) * weight lam n s| ≤
        (n : ℝ) ^ (-(rate f + 1 / 4)) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hcI : IntervalIntegrable (fun s : ℝ => (n : ℝ) ^ (-(rate f + 1 / 4)) * (s ^ 2)⁻¹)
      volume 2 (n / 2) := by
    refine ContinuousOn.intervalIntegrable
      (continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun x hx => ?_))
    rw [Set.uIcc_of_le (by linarith)] at hx
    have : 0 < x := by linarith [hx.1]
    positivity
  have h5 := intervalIntegral.norm_integral_le_of_norm_le (by linarith : (2 : ℝ) ≤ n / 2)
    (f := fun s => shape f n s * slowFactor f n (1 - 2 * s / n) *
      (normGeg lam (lowestIndex f n)).eval (1 - 2 * s / n) * weight lam n s)
    (Eventually.of_forall fun s hs => ?_) hcI
  · rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at h5
    refine h5.trans ?_
    have h6 := integral_inv_sq_le (show (2 : ℝ) ≤ n / 2 by linarith)
    have h7 : 0 ≤ (n : ℝ) ^ (-(rate f + 1 / 4)) := by positivity
    nlinarith
  · have hs1 : 2 ≤ s := hs.1.le
    have hs0 : 0 ≤ s := by linarith
    have hsn : s ≤ n := by linarith [hs.2]
    have a1 := htail s hs1 hs.2
    have a2 := slowFactor_bounds f hn (sq_le_one_of_range (n := n) (by omega) hs0 hsn)
    have a3 := weight_nonneg (lam := lam) hs0 hsn
    have a4 := abs_normGeg_le (show 0 < lam by linarith) (lowestIndex f n) (x := 1 - 2 * s / n)
      (by
        have := sq_le_one_of_range (n := n) (by omega) hs0 hsn
        exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
    have a5 := abs_nonneg (shape f n s)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg a3, abs_of_nonneg
      (by linarith [a2.1] : 0 ≤ slowFactor f n (1 - 2 * s / n))]
    calc _ ≤ |shape f n s| * 1 * 1 * weight lam n s := by
          gcongr
          exact a2.2.1
      _ = 1 * |shape f n s| * weight lam n s := by ring
      _ ≤ s * |shape f n s| * weight lam n s := by gcongr; linarith
      _ ≤ _ := a1

/-- The tail is small against the mass of the Gamma density. -/
theorem tail_le_mass (f : Family) {n : ℕ} (hn : 4 ≤ n) {M a : ℝ} (hM : 0 < M) (ha : 1 ≤ a)
    (h : Real.exp 1 * M ^ 4 ≤ Real.exp (Real.log n / 4)) :
    (n : ℝ) ^ (-(rate f + 1 / 4)) ≤ frontConst f n * Real.exp M * gammaMass a M * (1 / M ^ 3) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hfront := frontConst_ge f hn
  have hmassge := gammaMass_ge ha hM
  have hfp : 0 < (n : ℝ) ^ (-rate f) := by positivity
  have t1 : (n : ℝ) ^ (-rate f) * Real.exp M * (Real.exp (-(M + 1)) / M) ≤
      frontConst f n * Real.exp M * gammaMass a M := by
    have hf0 : 0 < frontConst f n := hfp.trans_le hfront
    gcongr
  have t2 : (n : ℝ) ^ (-rate f) * Real.exp M * (Real.exp (-(M + 1)) / M) =
      (n : ℝ) ^ (-rate f) * (Real.exp (-1) / M) := by
    rw [show -(M + 1) = -M + -1 by ring, Real.exp_add, Real.exp_neg M]
    field_simp
  have t3 : (n : ℝ) ^ (-(rate f + 1 / 4)) = (n : ℝ) ^ (-rate f) * Real.exp (-(Real.log n / 4)) := by
    rw [neg_add, Real.rpow_add hn0, rpow_eq_exp_log (by omega) (-(1 / 4))]
    congr 2; ring
  have t4 : Real.exp (-(Real.log n / 4)) ≤ Real.exp (-1) / M * (1 / M ^ 3) := by
    rw [Real.exp_neg, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have t6 : (Real.exp 1)⁻¹ / M * (1 / M ^ 3) = 1 / (Real.exp 1 * M ^ 4) := by field_simp
    rw [t6, one_div_mul_eq_div, one_le_div (by positivity)]
    exact h
  calc _ = (n : ℝ) ^ (-rate f) * Real.exp (-(Real.log n / 4)) := t3
    _ ≤ (n : ℝ) ^ (-rate f) * (Real.exp (-1) / M * (1 / M ^ 3)) := by gcongr
    _ = (n : ℝ) ^ (-rate f) * (Real.exp (-1) / M) * (1 / M ^ 3) := by ring
    _ ≤ _ := by rw [← t2]; gcongr

/-- The size of `M` and `c` in the window of dimensions. -/
theorem window_bounds (f : Family) {n : ℕ} (hn : 100 ≤ n) (hL : 20 ≤ Real.log n) {D : ℝ}
    (hD1 : 2 * rate f * Real.log n ≤ D) (hD2 : D ≤ 2 * rate f * Real.log n + 6) :
    Real.log n ≤ rate f * powerSum 1 (n - 2) ∧ rate f * powerSum 1 (n - 2) ≤ 3 * Real.log n ∧
      |(D - 2) / 2 - rate f * powerSum 1 (n - 2)| ≤ 5 := by
  have hk := rate_mem f
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hη := abs_le.1 (abs_powerSum_one_sub (show 4 ≤ n by omega))
  have hγ1 := Real.one_half_lt_eulerMascheroniConstant
  have hγ2 := Real.eulerMascheroniConstant_lt_two_thirds
  have h4n : (4 : ℝ) / n ≤ 1 / 25 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  refine ⟨by nlinarith [hη.1], by nlinarith [hη.2], ?_⟩
  have e1 : (D - 2) / 2 - rate f * powerSum 1 (n - 2) =
      (D / 2 - rate f * Real.log n) - 1 - rate f * (powerSum 1 (n - 2) - Real.log n) := by ring
  have e2 : 0 ≤ rate f * (powerSum 1 (n - 2) - Real.log n) :=
    mul_nonneg (by linarith) (by linarith [hη.1])
  have e3 : rate f * (powerSum 1 (n - 2) - Real.log n) ≤ 2 * 1 :=
    mul_le_mul hk.2 (by linarith [hη.2]) (by linarith [hη.1]) (by norm_num)
  rw [e1, abs_le]
  constructor <;> linarith

/-- The two asymptotic inequalities that make the errors small. -/
theorem eventually_small : ∀ᶠ L : ℝ in atTop, 6 * L * (3 * L) ^ 3 ≤ Real.exp L ∧
    Real.exp 1 * (3 * L) ^ 4 ≤ Real.exp (L / 4) := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    (tendsto_id.atTop_div_const (show (0 : ℝ) < 4 by norm_num))
  filter_upwards [h1.eventually_lt_const (show (0 : ℝ) < 1 / 162 by norm_num),
    h2.eventually_lt_const (show (0 : ℝ) < 1 / (Real.exp 1 * 12 ^ 4) by positivity)] with L h3 h4
  simp only [Function.comp, id] at h4
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)] at h3 h4
  constructor
  · nlinarith
  · rw [one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at h4
    nlinarith

/-- Collecting the errors: `I₁` is the integral over `[0, 2]`, `I₂` that of the polynomial, `T` the tail. -/
theorem collect_errors {h₁ N Z I₁ I₂ T E M A B' b : ℝ} (hh : 0 < h₁) (hN : 0 < N) (hZ : 0 < Z)
    (hb : b = h₁ * (N * I₁ + T)) (h1 : |I₁ - I₂| ≤ Z * (A / M ^ 3)) (h2 : |I₂ - Z * E| ≤ Z * (B' / M ^ 3))
    (h3 : |T| ≤ N * Z * (1 / M ^ 3)) :
    |(h₁ * N * Z)⁻¹ * b - E| ≤ (B' + A + 1) / M ^ 3 := by
  have hval : (h₁ * N * Z)⁻¹ * b - E = (I₁ - I₂) / Z + (I₂ - Z * E) / Z + T / (N * Z) := by
    rw [hb]; field_simp; ring
  have b1 : |(I₁ - I₂) / Z| ≤ A / M ^ 3 := by
    rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ, mul_comm]; exact h1
  have b2 : |(I₂ - Z * E) / Z| ≤ B' / M ^ 3 := by
    rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]; exact h2.trans (le_of_eq (mul_comm _ _))
  have b3 : |T / (N * Z)| ≤ 1 / M ^ 3 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < N * Z), div_le_iff₀ (by positivity), mul_comm]
    exact h3
  rw [hval]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add b1 b2) b3).trans (le_of_eq ?_))
  ring

/-- Proposition C of the written proof. -/
theorem lowest_expansion (f : Family) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ D : ℝ,
    2 * rate f * Real.log n ≤ D → D ≤ 2 * rate f * Real.log n + 6 → ∃ h : ℝ, 0 < h ∧
      ∀ M c : ℝ, M = rate f * powerSum 1 (n - 2) → c = (D - 2) / 2 - M →
        |h * monicResidue f n D (lowestIndex f n) - (-c / M + rate f *
          (powerSum 2 (n - 2) * (1 + 3 / 2 * c) + powerSum 3 (n - 2)) / M ^ 2)| ≤ K / M ^ 3 := by
  obtain ⟨K₁, hK₁, hexp⟩ := expProd_pow_expansion
  set B : ℝ := K₁ + 5 with hBdef
  obtain ⟨K₂, hK₂, hmom⟩ := moment_expansion (B := B) (by linarith)
  have hk := rate_mem f
  refine ⟨K₂ + ((1 + 3 * B) * K₂ + 1) + 1, by positivity, ?_⟩
  filter_upwards [tail_pointwise f, eventually_ge_atTop 100, tendsto_logN.eventually_ge_atTop 20,
    tendsto_logN.eventually eventually_small] with n htail hn hL hLasym D hD1 hD2
  have hn0 : (0 : ℝ) < n := by positivity
  have hkL : Real.log n ≤ rate f * Real.log n := by nlinarith
  have hkL2 : rate f * Real.log n ≤ 2 * Real.log n := by nlinarith
  obtain ⟨hM1, hM3, hc⟩ := window_bounds f hn hL hD1 hD2
  obtain ⟨h₁, hh₁, e₁⟩ := monicResidue_eq_integral f (show 4 ≤ n by omega) (show 4 ≤ D by linarith)
    ((isAllowed_iff f n (lowestIndex f n)).2 (by have := lowestIndex_eq f n; omega))
  have hl1 : 3 / 2 ≤ (D - 3) / 2 := by linarith
  have hl2 : (D - 3) / 2 ≤ rate f * Real.log n + 3 / 2 := by linarith
  have hac : (D - 3) / 2 + 1 / 2 = (D - 2) / 2 := by ring
  have hint := fun s h0 h2 => lowest_integrand f (show 4 ≤ n by omega) (lam := (D - 3) / 2) (s := s)
    (by linarith) h0 h2
  rw [hac] at hint
  obtain ⟨q, hq, hqe⟩ := hexp (n - 2) (rateN f) (by cases f <;> simp [rateN])
    (by cases f <;> simp [rateN])
  rw [rateN_cast] at hqe
  have p2 := powerSum_nonneg 2 (n - 2)
  have p2' := powerSum_le_two (le_refl 2) (n - 2)
  have p3 := powerSum_nonneg 3 (n - 2)
  have p3' := powerSum_le_two (show 2 ≤ 3 by norm_num) (n - 2)
  generalize powerSum 2 (n - 2) = Z₂ at *
  generalize powerSum 3 (n - 2) = Z₃ at *
  have hslow := fun s (hs : s ∈ Icc (0 : ℝ) 2) =>
    abs_slowTotal_sub f hn hL hl1 (by linarith : (D - 3) / 2 ≤ 2 * Real.log n + 3 / 2) hs.1 hs.2
  have htail' := abs_tail_integral_le f (show 4 ≤ n by omega) (show 1 / 2 ≤ (D - 3) / 2 by linarith)
    (htail _ (by linarith) hl2)
  have hFc := continuousOn_lowFactor f (show 4 ≤ n by omega) (show 1 / 2 ≤ (D - 3) / 2 by linarith)
  have hGc : Continuous fun s => shape f n s * slowFactor f n (1 - 2 * s / n) *
      (normGeg ((D - 3) / 2) (lowestIndex f n)).eval (1 - 2 * s / n) * weight ((D - 3) / 2) n s :=
    (((continuous_shape f n).mul ((continuous_slowFactor f n).comp
      (by fun_prop))).mul ((normGeg _ (lowestIndex f n)).continuous.comp (by fun_prop))).mul
      (continuous_weight' (by linarith) n)
  generalize hM₀ : rate f * powerSum 1 (n - 2) = M₀ at *
  have hM : 1 ≤ M₀ := by linarith
  have hM0 : 0 < M₀ := by linarith
  have hD' : 1 ≤ (D - 2) / 2 := by linarith
  have hDc : (D - 2) / 2 = M₀ + ((D - 2) / 2 - M₀) := by ring
  generalize (D - 2) / 2 - M₀ = c₀ at *
  rw [hDc] at hint hD'
  have hb3 : |(-(rate f * Z₂ / 2))| ≤ B := by
    rw [abs_neg, abs_of_nonneg (by have := hk.1; positivity)]; nlinarith
  have hb4 : |rate f * Z₃ / 3| ≤ B := by
    rw [abs_of_nonneg (by have := hk.1; positivity)]; nlinarith
  have hb5 : |q| ≤ B := hq.trans (by linarith)
  have ha : 0 < M₀ + c₀ := by linarith
  obtain ⟨m1, m2, m3, m4⟩ := hmom M₀ c₀ _ _ q hM ha (hc.trans (by linarith)) hb3 hb4 hb5
  have hmain := abs_integral_sub_le ha hM0 (by linarith : 0 ≤ B)
    (by positivity : 0 ≤ 6 * Real.log n / n) hb3 hb4 hb5 hFc
    (fun s hs => lowFactor_expansion (by linarith : K₁ ≤ B) hs (hslow s hs) fun z hz => by
      refine le_of_eq_of_le (congrArg abs ?_) (hqe z hz)
      ring) m1 m3
  have hZ := gammaMass_pos ha hM0
  have hfpos : 0 < frontConst f n :=
    lt_of_lt_of_le (by positivity) (frontConst_ge f (show 4 ≤ n by omega))
  have hG1 : ∫ s in (0 : ℝ)..2, shape f n s * slowFactor f n (1 - 2 * s / n) *
      (normGeg ((D - 3) / 2) (lowestIndex f n)).eval (1 - 2 * s / n) * weight ((D - 3) / 2) n s =
      frontConst f n * Real.exp M₀ * ∫ s in Ioc (0 : ℝ) 2, lowFactor f n ((D - 3) / 2) s *
        gammaWeight (M₀ + c₀) M₀ s := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => hint s hs.1 hs.2
  have hM3' : 0 < M₀ ^ 3 := by positivity
  have htail2 := tail_le_mass f (show 4 ≤ n by omega) hM0 hD'
    (le_trans (by gcongr) hLasym.2)
  have heps : 6 * Real.log n / n ≤ 1 / M₀ ^ 3 := by
    rw [div_le_div_iff₀ hn0 hM3', one_mul]
    have := hLasym.1
    rw [Real.exp_log hn0] at this
    refine le_trans ?_ this
    gcongr
  rw [← intervalIntegral.integral_add_adjacent_intervals (hGc.intervalIntegrable 0 2)
    (hGc.intervalIntegrable 2 (n / 2)), hG1] at e₁
  refine ⟨(h₁ * (frontConst f n * Real.exp M₀) * gammaMass (M₀ + c₀) M₀)⁻¹, by positivity, ?_⟩
  rintro M c rfl hcc
  obtain rfl : c = c₀ := by linarith
  have hE : -c / M + rate f * (Z₂ * (1 + 3 / 2 * c) + Z₃) / M ^ 2 =
      -c / M + (3 * (rate f * Z₃ / 3) - (2 + 3 * c) * -(rate f * Z₂ / 2)) / M ^ 2 := by ring
  rw [hE]
  refine collect_errors hh₁ (by positivity) hZ e₁ (hmain.trans ?_) m2 (htail'.trans htail2)
  calc _ ≤ (1 + 3 * B) * (gammaMass (M + c) M * (K₂ / M ^ 3)) + 1 / M ^ 3 * gammaMass (M + c) M := by
        gcongr
    _ = _ := by ring

end SharpCriticalDimensionsStringResidues
