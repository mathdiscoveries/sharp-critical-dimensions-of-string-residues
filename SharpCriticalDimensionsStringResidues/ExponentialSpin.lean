/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.ContourFormula
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The contour integral of an exponential

For `f = exp (a z)` with `a > 0`, and for `m ≥ 1`, the contour integral is `2 π (m - 1)! / a^m` times a series of positive
terms. Each term is a product of two Poisson weights `μ^N / N!`, without the factors `e^(-μ)`.
The integral is bounded below on the ellipse with `a sinh h = J + m`, under the condition `a e^(-h) ≥ 8`. The bound comes from
the terms in which both indices are within one standard deviation of the means.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Finset MeasureTheory Filter Topology

theorem factorial_upper {N : ℕ} (hN : 1 ≤ N) : (N.factorial : ℝ) ≤ Real.exp 1 * √N * (N / Real.exp 1) ^ N := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at h
  refine h.trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num)]
  field_simp

/-- A Poisson weight within one standard deviation of the mean. -/
theorem poisson_lower {μ : ℝ} (hμ : 0 < μ) {N : ℕ} (hN : 1 ≤ N) (h : ((N : ℝ) - μ) ^ 2 ≤ μ) :
    Real.exp μ * Real.exp (-2) / √N ≤ μ ^ N / N.factorial := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := factorial_upper hN
  have h2 : Real.exp (μ - 1) ≤ (μ * Real.exp 1 / N) ^ N := by
    have h3 : Real.exp (1 - N / μ) ≤ μ / N := by
      rw [← Real.le_log_iff_exp_le (by positivity)]
      have := Real.one_sub_inv_le_log_of_pos (show 0 < μ / N by positivity)
      rwa [inv_div] at this
    calc Real.exp (μ - 1) ≤ Real.exp (N * (2 - N / μ)) := by
          refine Real.exp_le_exp.2 ?_
          have h4 : (N : ℝ) * (2 - N / μ) = μ - ((N : ℝ) - μ) ^ 2 / μ := by field_simp; ring
          have h5 : ((N : ℝ) - μ) ^ 2 / μ ≤ 1 := by rw [div_le_one hμ]; exact h
          linarith
      _ = (Real.exp (1 - N / μ) * Real.exp 1) ^ N := by
          rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 2; ring
      _ ≤ (μ / N * Real.exp 1) ^ N := by gcongr
      _ = _ := by congr 1; ring
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc Real.exp μ * Real.exp (-2) * N.factorial
      ≤ Real.exp μ * Real.exp (-2) * (Real.exp 1 * √N * (N / Real.exp 1) ^ N) := by gcongr
    _ = Real.exp (μ - 1) * (N / Real.exp 1) ^ N * √N := by
        have : Real.exp μ * Real.exp (-2) * Real.exp 1 = Real.exp (μ - 1) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [← this]; ring
    _ ≤ (μ * Real.exp 1 / N) ^ N * (N / Real.exp 1) ^ N * √N := by gcongr
    _ = _ := by
        rw [← mul_pow]
        congr 2
        field_simp

/-- The lower bound for a partial sum of the series, which `re_polar_exp_ge` uses. -/
theorem poisson_diagonal_lower {a h : ℝ} (ha : 0 < a) {ν : ℕ} (hν : a * Real.sinh h = ν)
    (hbig : 4 ≤ a * Real.exp (-h) / 2) : ∃ M₀ : ℕ,
    Real.exp (a * Real.cosh h) * (Real.exp (-4) / (4 * √(a * Real.cosh h))) ≤
      ∑ p ∈ range M₀, Real.exp (ν * h) * (a / 2) ^ (ν + 2 * p) / ((ν + p).factorial * p.factorial) := by
  set μ₁ := a * Real.exp h / 2 with hμ₁
  set μ₂ := a * Real.exp (-h) / 2 with hμ₂
  have h1 : 0 < μ₁ := by positivity
  have h2 : 0 < μ₂ := by positivity
  have hsum : a * Real.cosh h = μ₁ + μ₂ := by rw [Real.cosh_eq]; ring
  have hdiff : μ₁ = ν + μ₂ := by rw [← hν, Real.sinh_eq]; ring
  have h21 : μ₂ ≤ μ₁ := by rw [hdiff]; have : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
                           linarith
  set w := ⌊√μ₂⌋₊ with hw
  have hsq : 2 ≤ √μ₂ := Real.le_sqrt_of_sq_le (by linarith)
  have hw1 : (w : ℝ) ≤ √μ₂ := Nat.floor_le (Real.sqrt_nonneg _)
  have hw2 : √μ₂ / 2 ≤ w := by have := Nat.lt_floor_add_one √μ₂; rw [← hw] at this; linarith
  have hss : √μ₂ * √μ₂ = μ₂ := Real.mul_self_sqrt h2.le
  set p₀ := ⌈μ₂⌉₊ with hp₀
  have hp1 : μ₂ ≤ p₀ := Nat.le_ceil _
  have hp2 : (p₀ : ℝ) < μ₂ + 1 := Nat.ceil_lt_add_one h2.le
  have hterm : ∀ k ∈ range w, Real.exp (μ₁ + μ₂) * (Real.exp (-4) / (2 * (√μ₁ * √μ₂))) ≤
      Real.exp (ν * h) * (a / 2) ^ (ν + 2 * (p₀ + k)) / ((ν + (p₀ + k)).factorial * (p₀ + k).factorial) := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ w := by exact_mod_cast mem_range.1 hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    set p := p₀ + k with hp
    have hpr : (p : ℝ) = p₀ + k := by rw [hp]; push_cast; ring
    have hd1 : 0 ≤ (p : ℝ) - μ₂ := by rw [hpr]; linarith
    have hd2 : (p : ℝ) - μ₂ ≤ √μ₂ := by rw [hpr]; linarith
    have hd3 : ((p : ℝ) - μ₂) ^ 2 ≤ μ₂ := by nlinarith
    have hp0 : 1 ≤ p := by
      have : (0 : ℝ) < p := by linarith
      exact_mod_cast this
    have b2 := poisson_lower h2 hp0 hd3
    have b1 := poisson_lower h1 (show 1 ≤ ν + p by omega) (by
      push_cast
      rw [show (ν : ℝ) + p - μ₁ = p - μ₂ by rw [hdiff]; ring]
      linarith)
    have hs2 : √(p : ℝ) ≤ √2 * √μ₂ := by
      rw [← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      nlinarith
    have hs1 : √((ν + p : ℕ) : ℝ) ≤ √2 * √μ₁ := by
      rw [← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      push_cast
      nlinarith
    have h22 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp0)
    have hsp1 : 0 < √((ν + p : ℕ) : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < ν + p))
    have e1 : Real.exp (ν * h) * (a / 2) ^ (ν + 2 * p) = μ₁ ^ (ν + p) * μ₂ ^ p := by
      have e2 : Real.exp (ν * h) = Real.exp h ^ (ν + p) * Real.exp (-h) ^ p := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      rw [e2, hμ₁, hμ₂, show a * Real.exp h / 2 = a / 2 * Real.exp h by ring,
        show a * Real.exp (-h) / 2 = a / 2 * Real.exp (-h) by ring, mul_pow, mul_pow,
        show ν + 2 * p = (ν + p) + p by ring, pow_add (a / 2)]
      ring
    rw [e1]
    calc Real.exp (μ₁ + μ₂) * (Real.exp (-4) / (2 * (√μ₁ * √μ₂)))
        ≤ Real.exp (μ₁ + μ₂) * (Real.exp (-4) / (√((ν + p : ℕ) : ℝ) * √(p : ℝ))) := by
          have h23 : √((ν + p : ℕ) : ℝ) * √(p : ℝ) ≤ 2 * (√μ₁ * √μ₂) := by
            calc √((ν + p : ℕ) : ℝ) * √(p : ℝ) ≤ (√2 * √μ₁) * (√2 * √μ₂) := by gcongr
              _ = (√2 * √2) * (√μ₁ * √μ₂) := by ring
              _ = _ := by rw [h22]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_pos _).le
            (by positivity) h23) (Real.exp_pos _).le
      _ = (Real.exp μ₁ * Real.exp (-2) / √((ν + p : ℕ) : ℝ)) * (Real.exp μ₂ * Real.exp (-2) / √(p : ℝ)) := by
          have : Real.exp (-4) = Real.exp (-2) * Real.exp (-2) := by rw [← Real.exp_add]; norm_num
          rw [Real.exp_add, this]; field_simp
      _ ≤ (μ₁ ^ (ν + p) / (ν + p).factorial) * (μ₂ ^ p / p.factorial) := by gcongr
      _ = _ := by field_simp
  refine ⟨p₀ + w, ?_⟩
  rw [sum_range_add]
  refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun p _ => by positivity))
  refine le_trans ?_ (sum_le_sum hterm)
  rw [sum_const, card_range, nsmul_eq_mul, hsum]
  have hs1 : 0 < √μ₁ := Real.sqrt_pos.2 h1
  have hs2 : 0 < √μ₂ := Real.sqrt_pos.2 h2
  have h3 : √μ₁ ≤ √(μ₁ + μ₂) := Real.sqrt_le_sqrt (by linarith)
  calc Real.exp (μ₁ + μ₂) * (Real.exp (-4) / (4 * √(μ₁ + μ₂)))
      ≤ Real.exp (μ₁ + μ₂) * (Real.exp (-4) / (4 * √μ₁)) := by gcongr
    _ = √μ₂ / 2 * (Real.exp (μ₁ + μ₂) * (Real.exp (-4) / (2 * (√μ₁ * √μ₂)))) := by field_simp; ring
    _ ≤ _ := by gcongr

theorem norm_ell_le {h : ℝ} (θ : ℝ) : ‖ell h θ‖ ≤ Real.cosh h := by
  rw [ell, Complex.cosh, norm_div, Complex.norm_ofNat, Real.cosh_eq]
  gcongr
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [Complex.norm_exp, Complex.norm_exp]
  simp

/-- The double integral is small for a function that is small on the ellipse and inside it. -/
theorem norm_polar_le {h : ℝ} (m ν : ℕ) {f : ℂ → ℂ} {K : ℝ}
    (hf : ∀ θ : ℝ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ‖f (u * ell h θ)‖ ≤ K) :
    ‖polar h m ν f‖ ≤ 2 * Real.pi * (Real.cosh h ^ m * K) := by
  have h1 : ∀ θ : ℝ, ‖∫ u in (0 : ℝ)..1, polarIntegrand h m ν f θ u‖ ≤ Real.cosh h ^ m * K := by
    intro θ
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := polarIntegrand h m ν f θ) (C := Real.cosh h ^ m * K) (fun u hu => by
        rw [Set.uIoc_of_le zero_le_one] at hu
        have hu1 : ‖(1 - u : ℂ)‖ ≤ 1 := by
          rw [show (1 - u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [hu.2])]
          linarith [hu.1]
        have h2 : ‖Complex.exp (-(ν * θ) * Complex.I)‖ = 1 := by
          rw [Complex.norm_exp]; simp
        unfold polarIntegrand
        rw [norm_mul, norm_mul, norm_mul, h2, one_mul, norm_pow, norm_pow]
        have h3 := norm_ell_le (h := h) θ
        have h4 := hf θ u hu.1.le hu.2
        calc _ ≤ Real.cosh h ^ m * (1 ^ (m - 1) * K) := by gcongr
          _ = _ := by rw [one_pow, one_mul])
    simpa using this
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
    (f := fun θ => ∫ u in (0 : ℝ)..1, polarIntegrand h m ν f θ u) (C := Real.cosh h ^ m * K) fun θ _ => h1 θ
  rw [sub_neg_eq_add, abs_of_pos (by linarith [Real.pi_pos])] at h2
  unfold polar
  linarith

/-- The double integral of a power, in the form used for the exponential series. -/
theorem polar_pow_nonneg (h : ℝ) {m : ℕ} (hm : 1 ≤ m) (J q : ℕ) : ∃ r : ℝ, 0 ≤ r ∧
    polar h m (J + m) (fun z => z ^ q) = (r : ℂ) ∧ ∀ p, q = J + 2 * p →
      r = 2 * Real.pi * Real.exp ((J + m : ℕ) * h) * ((m - 1).factorial * q.factorial) /
        (2 ^ (J + m + 2 * p) * ((J + m + p).factorial * p.factorial)) := by
  have hd : (3 : ℝ) ≤ 2 * m + 3 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
                                      linarith
  refine ⟨_, ?_, polar_pow_eq h hm J q, ?_⟩
  · refine mul_nonneg (by positivity) ?_
    by_cases hq : ∃ p, q = J + 2 * p
    · obtain ⟨p, hp⟩ := hq
      rw [(monicCoeff_X_pow hd q J).1 p hp]
      exact (monomialCoeff_pos hd J p).le
    · rw [(monicCoeff_X_pow hd q J).2 fun p hp => hq ⟨p, hp⟩]
  · rintro p rfl
    rw [(monicCoeff_X_pow hd (J + 2 * p) J).1 p rfl, monomialCoeff, facRatio_eq,
      show 2 * (J : ℝ) + (2 * m + 3) - 1 = 2 * ((J + m : ℕ) : ℝ) + 2 by push_cast; ring, evenRising_eq]
    rw [pow_add (2 : ℝ) (J + m) (2 * p), show (2 : ℝ) ^ (2 * p) = 2 ^ p * 2 ^ p by rw [← pow_add, two_mul]]
    field_simp

theorem tendsto_exp_partial (r : ℝ) :
    Tendsto (fun M : ℕ => ∑ q ∈ range M, r ^ q / q.factorial) atTop (𝓝 (Real.exp r)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) r
  rw [← Real.exp_eq_exp_ℝ] at h
  exact h.tendsto_sum_nat

/-- The remainder of the exponential series is monotone on the nonnegative reals. -/
theorem exp_tail_mono {r A : ℝ} (hr : 0 ≤ r) (hA : r ≤ A) (M : ℕ) :
    Real.exp r - ∑ q ∈ range M, r ^ q / q.factorial ≤ Real.exp A - ∑ q ∈ range M, A ^ q / q.factorial := by
  have hmono : Monotone fun M : ℕ => ∑ q ∈ range M, A ^ q / q.factorial - ∑ q ∈ range M, r ^ q / q.factorial := by
    refine monotone_nat_of_le_succ fun M => ?_
    rw [sum_range_succ, sum_range_succ]
    have : r ^ M / M.factorial ≤ A ^ M / M.factorial := by gcongr
    linarith
  have := hmono.ge_of_tendsto ((tendsto_exp_partial A).sub (tendsto_exp_partial r)) M
  linarith

/-- The lower bound for the contour integral of `exp (a z)`. -/
theorem re_polar_exp_ge {a h : ℝ} (ha : 0 < a) {m J : ℕ} (hm : 1 ≤ m)
    (hν : a * Real.sinh h = (J + m : ℕ)) (hbig : 4 ≤ a * Real.exp (-h) / 2) :
    2 * Real.pi * ((m - 1).factorial / a ^ m) *
      (Real.exp (a * Real.cosh h) * (Real.exp (-4) / (4 * √(a * Real.cosh h)))) ≤
      (polar h m (J + m) fun z => Complex.exp (a * z)).re := by
  obtain ⟨M₀, hM₀⟩ := poisson_diagonal_lower ha hν hbig
  choose r hr0 hr1 hr2 using fun q => polar_pow_nonneg h hm J q
  set P : ℕ → ℂ → ℂ := fun M z => ∑ q ∈ range M, ((a ^ q / q.factorial : ℝ) : ℂ) * z ^ q with hP
  have hPc : ∀ M, Continuous (P M) := fun M => by
    simp only [hP]; exact continuous_finsetSum _ fun q _ => by fun_prop
  have hPv : ∀ M, polar h m (J + m) (P M) = ((∑ q ∈ range M, a ^ q / q.factorial * r q : ℝ) : ℂ) := by
    intro M
    simp only [hP]
    rw [polar_sum h m (J + m) (range M) (fun q => ((a ^ q / q.factorial : ℝ) : ℂ)) (fun q z => z ^ q)
      fun q => by fun_prop]
    simp only [hr1]
    push_cast
    rfl
  have hlow : ∀ M, J + 2 * M₀ ≤ M → 2 * Real.pi * ((m - 1).factorial / a ^ m) *
      (Real.exp (a * Real.cosh h) * (Real.exp (-4) / (4 * √(a * Real.cosh h)))) ≤
      ∑ q ∈ range M, a ^ q / q.factorial * r q := by
    intro M hM
    have h1 : ∑ p ∈ range M₀, a ^ (J + 2 * p) / (J + 2 * p).factorial * r (J + 2 * p) ≤
        ∑ q ∈ range M, a ^ q / q.factorial * r q := by
      rw [← sum_image (s := range M₀) (g := fun p => J + 2 * p) (f := fun q => a ^ q / q.factorial * r q)
        (fun x _ y _ hxy => by simpa using hxy)]
      refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ => mul_nonneg (by positivity) (hr0 q)
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      rw [mem_range] at hp ⊢; omega
    refine le_trans ?_ h1
    refine (mul_le_mul_of_nonneg_left hM₀ (by positivity)).trans (le_of_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [hr2 _ p rfl, div_pow, show J + m + 2 * p = m + (J + 2 * p) by ring, pow_add a m]
    field_simp
  have hlim : Tendsto (fun M => (polar h m (J + m) (P M)).re) atTop
      (𝓝 (polar h m (J + m) fun z => Complex.exp (a * z)).re) := by
    refine (Complex.continuous_re.tendsto _).comp ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun M : ℕ => 2 * Real.pi * (Real.cosh h ^ m *
        (Real.exp (a * Real.cosh h) - ∑ q ∈ range M, (a * Real.cosh h) ^ q / q.factorial))) atTop (𝓝 0) := by
      have := (((tendsto_exp_partial (a * Real.cosh h)).const_sub
        (Real.exp (a * Real.cosh h))).const_mul (Real.cosh h ^ m)).const_mul (2 * Real.pi)
      simpa using this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) hz
    have e : polar h m (J + m) (P M) - polar h m (J + m) (fun z => Complex.exp (a * z)) =
        polar h m (J + m) (fun z => P M z + (-1) * Complex.exp (a * z)) := by
      rw [polar_add h m (J + m) (hPc M) (g := fun z => (-1) * Complex.exp (a * z)) (by fun_prop),
        polar_const_mul]
      ring
    rw [e]
    refine norm_polar_le m (J + m) fun θ u hu0 hu1 => ?_
    set z := (u : ℂ) * ell h θ with hz'
    have hzn : ‖(a : ℂ) * z‖ ≤ a * Real.cosh h := by
      rw [norm_mul, hz', norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos ha, abs_of_nonneg hu0]
      have h1 := norm_ell_le (h := h) θ
      calc a * (u * ‖ell h θ‖) ≤ a * (1 * Real.cosh h) := by gcongr
        _ = _ := by rw [one_mul]
    have h2 := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum ((a : ℂ) * z) M
    have e2 : P M z + (-1) * Complex.exp (a * z) =
        -(Complex.exp (a * z) - ∑ q ∈ range M, (a * z) ^ q / q.factorial) := by
      have : P M z = ∑ q ∈ range M, (a * z) ^ q / q.factorial := by
        simp only [hP]
        refine sum_congr rfl fun q _ => ?_
        push_cast; rw [mul_pow]; ring
      rw [this]; ring
    rw [e2, norm_neg]
    exact h2.trans (exp_tail_mono (norm_nonneg _) hzn M)
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (J + 2 * M₀)] with M hM
  rw [hPv M, Complex.ofReal_re]
  exact hlow M hM

end SharpCriticalDimensionsStringResidues
