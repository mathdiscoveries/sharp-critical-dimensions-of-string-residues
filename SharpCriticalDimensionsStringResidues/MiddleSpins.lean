/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.HalfPolar
public import SharpCriticalDimensionsStringResidues.FarPointwise

/-!
# The middle spins

For data as in `MidData`, the polar integral of the weighted product is compared with the one of an exponential, over
the half of the ellipse with `|θ| ≤ π / 2`. All errors together are smaller than the main term. So the coefficient of
spin `J` of `gridProd n e` in dimension `2 (p + 1) + 3` is positive if `J` has the parity of the degree.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Finset MeasureTheory Polynomial

/-- The weighted product as a function of the scattering variable `z`. -/
def prodFun (n : ℕ) (e : ℕ → ℕ) (z : ℂ) : ℂ := wprod (n - 1) e (n / 2 * (1 - z))

/-- The exponential that replaces the weighted product near the peak. -/
def expFun (n : ℕ) (e : ℕ → ℕ) (s : ℝ) (z : ℂ) : ℂ :=
  wprodR (n - 1) e s * Complex.exp (-(slopeSum (n - 1) e s) * (n / 2 * (1 - z) - s))

theorem continuous_prodFun (n : ℕ) (e : ℕ → ℕ) : Continuous (prodFun n e) := by
  unfold prodFun wprod; fun_prop

theorem continuous_expFun (n : ℕ) (e : ℕ → ℕ) (s : ℝ) : Continuous (expFun n e s) := by
  unfold expFun; fun_prop

/-- The weighted product is a positive multiple of the polynomial with the grid zeros. -/
theorem prodFun_eq {n : ℕ} (e : ℕ → ℕ) (z : ℂ) :
    prodFun n e z = ((∏ j ∈ Icc 1 (n - 1), ((n : ℝ) / (2 * j)) ^ e j : ℝ) : ℂ) * aeval z (gridProd n e) := by
  unfold prodFun wprod gridProd
  rw [map_prod, Complex.ofReal_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  rw [mem_Icc] at hj
  have h1 : (j : ℂ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  have h2 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [map_pow, map_sub, aeval_X, aeval_C, Complex.ofReal_pow, ← mul_pow, gridZero]
  congr 1
  simp only [Complex.coe_algebraMap]
  push_cast
  field_simp
  ring

theorem gridProd_aeval_neg {n k : ℕ} {e : ℕ → ℕ} (he : IsWeight n k e) (z : ℂ) :
    aeval (-z) (gridProd n e) = (-1) ^ gridDeg n e * aeval z (gridProd n e) := by
  unfold gridProd gridDeg
  rw [map_prod, map_prod, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_nbij' (fun j => n - j) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [mem_Icc] at hj ⊢; omega
  · intro j hj; simp only [mem_Icc] at hj ⊢; omega
  · intro j hj; simp only [mem_Icc] at hj; omega
  · intro j hj; simp only [mem_Icc] at hj; omega
  · intro j hj
    rw [he.symm j hj]
    rw [mem_Icc] at hj
    have h2 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [map_pow, map_pow, ← mul_pow]
    congr 1
    simp only [map_sub, aeval_X, aeval_C, gridZero, Complex.coe_algebraMap]
    push_cast [Nat.cast_sub (by omega : j ≤ n)]
    field_simp
    ring

theorem prodFun_neg {n k : ℕ} {e : ℕ → ℕ} (he : IsWeight n k e) {J : ℕ} (hJ : J % 2 = gridDeg n e % 2) (z : ℂ) :
    prodFun n e (-z) = (-1) ^ J * prodFun n e z := by
  rw [prodFun_eq, prodFun_eq, gridProd_aeval_neg he, neg_one_pow_eq_pow_mod_two (n := gridDeg n e), ← hJ,
    ← neg_one_pow_eq_pow_mod_two]
  ring

/-- The polar integral of the weighted product carries the sign of the coefficient. -/
theorem monicCoeff_pos_of_polar {n m J : ℕ} {e : ℕ → ℕ} (h : ℝ) (hm : 1 ≤ m)
    (hp : 0 < (polar h m (J + m) (prodFun n e)).re) : 0 < monicCoeff (2 * m + 3) J (gridProd n e) := by
  have h1 : prodFun n e = fun z => ((∏ j ∈ Icc 1 (n - 1), ((n : ℝ) / (2 * j)) ^ e j : ℝ) : ℂ) *
    aeval z (gridProd n e) := funext fun z => prodFun_eq e z
  rw [h1, polar_const_mul, polar_polynomial h hm, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc] at hp
  refine pos_of_mul_pos_right hp ?_
  have := Real.pi_pos
  exact mul_nonneg (prod_nonneg fun j _ => by positivity) (by positivity)

namespace MidData

variable {n k p J : ℕ} {e : ℕ → ℕ} {q s h : ℝ}

theorem expFun_eq (z : ℂ) : expFun n e s z =
    ((wprodR (n - 1) e s * Real.exp (slopeSum (n - 1) e s * s - expRate n e s) : ℝ) : ℂ) *
      Complex.exp (expRate n e s * z) := by
  rw [expFun, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add, expRate]
  congr 2
  push_cast
  ring

/-- The constant of the exponential times its largest value. -/
theorem peak_value (d : MidData n k e p J q s h) :
    wprodR (n - 1) e s * Real.exp (slopeSum (n - 1) e s * s - expRate n e s) *
      Real.exp (expRate n e s * Real.cosh h) = wprodR (n - 1) e s * Real.exp (p + 1) := by
  rw [mul_assoc, ← Real.exp_add, ← d.eq_cosh, expRate]
  congr 2; ring

/-- The sum of the two regional bounds holds everywhere on the half ellipse. -/
theorem pointwise (d : MidData n k e p J q s h) {θ u : ℝ} (hθ : |θ| ≤ Real.pi / 2) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖polarIntegrand h (p + 1) (J + (p + 1)) (prodFun n e) θ u -
      polarIntegrand h (p + 1) (J + (p + 1)) (expFun n e s) θ u‖ ≤
    unitSize n e p s h * (24580 * (17164 * curvC) / slopeSum (n - 1) e s *
      ((1 + ((innerVar n e s h u - p) / √p) ^ 2)⁻¹ * Real.exp (-(slopeSum (n - 1) e s * n / 80 * θ ^ 2)))) +
    2 * (unitSize n e p s h / (expRate n e s * Real.cosh h * (n : ℝ) ^ 2)) := by
  have hs1 : s < 1 := by have := d.s_hi; norm_num at this; linarith
  have hW := wprodR_pos (N := n - 1) (e := e) hs1
  have hU : 0 < unitSize n e p s h := by
    have := d.expRate_pos; have := Real.cosh_pos h
    unfold unitSize; positivity
  have hpi := Real.pi_pos
  have hΛ : 0 < slopeSum (n - 1) e s := by linarith [d.slope_big]
  have hC : 0 < curvC := by unfold curvC; norm_num
  have hn : (0 : ℝ) < n := by linarith [d.n_big]
  have ha := d.expRate_pos
  have hX := Real.cosh_pos h
  have h1 : polarIntegrand h (p + 1) (J + (p + 1)) (prodFun n e) θ u -
      polarIntegrand h (p + 1) (J + (p + 1)) (expFun n e s) θ u =
      polarIntegrand h (p + 1) (J + (p + 1)) (fun z => prodFun n e z - expFun n e s z) θ u := by
    unfold polarIntegrand; ring
  rw [h1]
  refine (norm_polarIntegrand_le h (p + 1) _ _ θ hu1).trans ?_
  rw [Nat.add_sub_cancel, ← mul_assoc]
  by_cases hnear : IsNear n e p s h θ u
  · refine (d.near_pointwise (hθ.trans (by linarith)) hu0 hu1 hnear).trans ?_
    have : 0 ≤ 2 * (unitSize n e p s h / (expRate n e s * Real.cosh h * (n : ℝ) ^ 2)) := by positivity
    linarith
  · have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc (abs_le.1 hθ)
    have h2 := d.far_exp hu0 hu1 hnear
    have h3 := d.far_prod hcos hu0 hu1 hnear
    have h4 : ‖expFun n e s (u * ell h θ)‖ = wprodR (n - 1) e s *
        Real.exp (-(slopeSum (n - 1) e s) * ((gridPoint n h θ u).re - s)) := by
      unfold expFun
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW, Complex.norm_exp]
      congr 2
      rw [← gridPoint, ← Complex.ofReal_neg, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
    have h5 : 0 ≤ Real.cosh h ^ (p + 1) * (1 - u) ^ p := by
      have : 0 ≤ 1 - u := by linarith
      positivity
    have h6 : 0 ≤ unitSize n e p s h * (24580 * (17164 * curvC) / slopeSum (n - 1) e s *
      ((1 + ((innerVar n e s h u - p) / √p) ^ 2)⁻¹ *
        Real.exp (-(slopeSum (n - 1) e s * n / 80 * θ ^ 2)))) := by positivity
    have h7 : ‖prodFun n e (u * ell h θ)‖ = ‖wprod (n - 1) e (gridPoint n h θ u)‖ := rfl
    calc _ ≤ Real.cosh h ^ (p + 1) * (1 - u) ^ p *
          (‖prodFun n e (u * ell h θ)‖ + ‖expFun n e s (u * ell h θ)‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by rw [mul_add, h4, h7]; linarith

/-- The error over the half ellipse. -/
theorem norm_half_sub_le (d : MidData n k e p J q s h) :
    ‖halfPolar h (p + 1) (J + (p + 1)) (prodFun n e) - halfPolar h (p + 1) (J + (p + 1)) (expFun n e s)‖ ≤
    unitSize n e p s h / (expRate n e s * Real.cosh h) *
      (24580 * (17164 * curvC) / slopeSum (n - 1) e s * (√p * Real.pi *
        √(Real.pi / (slopeSum (n - 1) e s * n / 80))) + 2 * Real.pi / (n : ℝ) ^ 2) := by
  have hs1 : s < 1 := by have := d.s_hi; norm_num at this; linarith
  have hW := wprodR_pos (N := n - 1) (e := e) hs1
  have ha := d.expRate_pos
  have hX := Real.cosh_pos h
  have hU : 0 < unitSize n e p s h := by unfold unitSize; positivity
  have hpi := Real.pi_pos
  have hΛ : 0 < slopeSum (n - 1) e s := by linarith [d.slope_big]
  have hC : 0 < curvC := by unfold curvC; norm_num
  have hn : (0 : ℝ) < n := by linarith [d.n_big]
  have hp : (0 : ℝ) < p := by exact_mod_cast d.p_pos
  have hc1 := continuous_prodFun n e
  have hc2 := continuous_expFun n e s
  set U := unitSize n e p s h
  set K := 24580 * (17164 * curvC) / slopeSum (n - 1) e s
  have hK : 0 < K := by positivity
  set b := slopeSum (n - 1) e s * n / 80
  have hb : 0 < b := by positivity
  set A := expRate n e s * Real.cosh h with hA
  have hA0 : 0 < A := by positivity
  set E := 2 * (U / (A * (n : ℝ) ^ 2)) with hE
  have hcI : Continuous fun u : ℝ => (1 + ((innerVar n e s h u - p) / √p) ^ 2)⁻¹ := by
    unfold innerVar
    refine Continuous.inv₀ (by fun_prop) fun u => by positivity
  have h1 : ∀ θ : ℝ, |θ| ≤ Real.pi / 2 →
      ‖(∫ u in (0 : ℝ)..1, polarIntegrand h (p + 1) (J + (p + 1)) (prodFun n e) θ u) -
        ∫ u in (0 : ℝ)..1, polarIntegrand h (p + 1) (J + (p + 1)) (expFun n e s) θ u‖ ≤
      U * (K * (√p / A * Real.pi)) * Real.exp (-(b * θ ^ 2)) + E := by
    intro θ hθ
    rw [← intervalIntegral.integral_sub ((continuous_slice h _ _ hc1 θ).intervalIntegrable _ _)
      ((continuous_slice h _ _ hc2 θ).intervalIntegrable _ _)]
    have h2 : IntervalIntegrable (fun u => (1 + ((innerVar n e s h u - p) / √p) ^ 2)⁻¹ *
        (U * K * Real.exp (-(b * θ ^ 2))) + E) volume 0 1 :=
      ((hcI.mul continuous_const).add continuous_const).intervalIntegrable _ _
    have h5 : IntervalIntegrable (fun u => (1 + ((innerVar n e s h u - p) / √p) ^ 2)⁻¹ *
        (U * K * Real.exp (-(b * θ ^ 2)))) volume 0 1 :=
      (hcI.mul continuous_const).intervalIntegrable _ _
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun u hu => ?_) h2).trans ?_
    · refine (d.pointwise hθ hu.1.le hu.2).trans (le_of_eq ?_)
      ring
    · rw [intervalIntegral.integral_add h5
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const, sub_zero, one_smul]
      have h3 := integral_peak_le (b := A) (c := p) (d := √p) hA0 (Real.sqrt_pos.2 hp)
      have h4 : ∫ u in (0 : ℝ)..1, (1 + ((innerVar n e s h u - p) / √p) ^ 2)⁻¹ ≤ √p / A * Real.pi := h3
      calc _ ≤ √p / A * Real.pi * (U * K * Real.exp (-(b * θ ^ 2))) + E := by gcongr
        _ = _ := by ring
  unfold halfPolar
  rw [← intervalIntegral.integral_sub ((continuous_inner h _ _ hc1).intervalIntegrable _ _)
    ((continuous_inner h _ _ hc2).intervalIntegrable _ _)]
  have h2 : Continuous fun θ : ℝ => U * (K * (√p / A * Real.pi)) * Real.exp (-(b * θ ^ 2)) := by fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    (Filter.Eventually.of_forall fun θ hθ => h1 θ (abs_le.2 ⟨hθ.1.le, hθ.2⟩))
    ((h2.add continuous_const).intervalIntegrable _ _)).trans ?_
  rw [intervalIntegral.integral_add (h2.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have h3 := integral_angle_le hb
  calc _ ≤ U * (K * (√p / A * Real.pi)) * √(Real.pi / b) + (Real.pi / 2 - -(Real.pi / 2)) * E := by gcongr
    _ = _ := by rw [hE]; field_simp; ring

/-- The other half of the exponential. -/
theorem norm_exp_rest_le (d : MidData n k e p J q s h) :
    ‖polar h (p + 1) (J + (p + 1)) (expFun n e s) - halfPolar h (p + 1) (J + (p + 1)) (expFun n e s)‖ ≤
      unitSize n e p s h / (expRate n e s * Real.cosh h) * (Real.pi / (n : ℝ) ^ 2) := by
  have hs1 : s < 1 := by have := d.s_hi; norm_num at this; linarith
  have hW := wprodR_pos (N := n - 1) (e := e) hs1
  have ha := d.expRate_pos
  have hX := Real.cosh_pos h
  have hpi := Real.pi_pos
  have hn : (0 : ℝ) < n := by linarith [d.n_big]
  have hpv := d.peak_value
  set c := wprodR (n - 1) e s * Real.exp (slopeSum (n - 1) e s * s - expRate n e s) with hcdef
  have hc : 0 < c := by positivity
  refine (norm_polar_sub_half_le (p + 1) _ (continuous_expFun n e s) (K := c) ?_).trans ?_
  · intro θ h1 h2 u hu0 _
    rw [expFun_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, Complex.norm_exp,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, ell_re]
    have h3 : Real.cos θ ≤ 0 := by
      rw [← Real.cos_abs]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)
    have h4 : expRate n e s * (u * (Real.cosh h * Real.cos θ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ha.le (mul_nonpos_of_nonneg_of_nonpos hu0
        (mul_nonpos_of_nonneg_of_nonpos hX.le h3))
    calc c * _ ≤ c * 1 := by gcongr; exact Real.exp_le_one_iff.2 h4
      _ = c := mul_one c
  · set a := expRate n e s with hadef
    set X := Real.cosh h
    have hL := d.log_big
    have hq := d.q_big
    have hq1 := d.q_one
    have hqn := d.q_le
    have hX1 : 1 ≤ X := Real.one_le_cosh h
    have hR := d.rate_mul_le
    have hΛ := d.slope_big
    have hlogs : n ≤ a * X := by
      rw [hadef, expRate]
      calc (n : ℝ) = 2 * n / 2 * 1 := by ring
        _ ≤ _ := by gcongr; linarith
    have h6 : (a * X) ^ (p + 1) * (n : ℝ) ^ 2 ≤ Real.exp (a * X) := by
      have h7 : a * X ≤ (n : ℝ) ^ 2 := by
        have : a * X * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := hR.trans (le_of_eq (by ring))
        exact le_of_mul_le_mul_right this (by positivity)
      calc (a * X) ^ (p + 1) * (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2) ^ (p + 1) * (n : ℝ) ^ 2 := by gcongr
        _ = Real.exp (((2 * (p + 1) + 2 : ℕ) : ℝ) * Real.log n) := by
            rw [Real.exp_nat_mul, Real.exp_log hn]; ring
        _ ≤ _ := by
            rw [Real.exp_le_exp]
            refine le_trans ?_ hlogs
            have h8 := d.p_le_log
            push_cast
            calc (2 * ((p : ℝ) + 1) + 2) * Real.log n ≤ (2 * (3 * Real.log n) + Real.log n) * Real.log n := by
                  gcongr; linarith
              _ = 7 * Real.log n ^ 2 := by ring
              _ ≤ 10 ^ 60 * Real.log n ^ 2 := by gcongr; norm_num
              _ ≤ n := hq.trans hqn
    have h9 : wprodR (n - 1) e s * Real.exp (p + 1) = c * Real.exp (a * X) := hpv.symm
    have h10 : (1 : ℝ) ≤ p.factorial := by exact_mod_cast Nat.factorial_pos p
    rw [unitSize, ← hadef, h9]
    have h11 : Real.pi * (X ^ (p + 1) * c) =
        Real.pi * c / (a ^ (p + 1) * (n : ℝ) ^ 2) * ((a * X) ^ (p + 1) * (n : ℝ) ^ 2) := by
      rw [mul_pow]; field_simp
    have h12 : c * Real.exp (a * X) * X * p.factorial / a ^ p / (a * X) * (Real.pi / (n : ℝ) ^ 2) =
        Real.pi * c / (a ^ (p + 1) * (n : ℝ) ^ 2) * (Real.exp (a * X) * p.factorial) := by
      rw [pow_succ a p]; field_simp
    rw [h11, h12]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact h6.trans (le_mul_of_one_le_right (Real.exp_pos _).le h10)

/-- The main term. -/
theorem main_ge (d : MidData n k e p J q s h) :
    unitSize n e p s h / (expRate n e s * Real.cosh h) *
      (2 * Real.pi * (Real.exp (-4) / (4 * √(slopeSum (n - 1) e s * n)))) ≤
    (polar h (p + 1) (J + (p + 1)) (expFun n e s)).re := by
  have hs1 : s < 1 := by have := d.s_hi; norm_num at this; linarith
  have hW := wprodR_pos (N := n - 1) (e := e) hs1
  have ha := d.expRate_pos
  have hX := Real.cosh_pos h
  have hX2 := d.cosh_le_two
  have hpi := Real.pi_pos
  have hn := d.n_big
  have hΛ := d.slope_big
  have hpv := d.peak_value
  set c := wprodR (n - 1) e s * Real.exp (slopeSum (n - 1) e s * s - expRate n e s) with hcdef
  have hc : 0 < c := by positivity
  have h1 : expFun n e s = fun z => (c : ℂ) * Complex.exp (expRate n e s * z) := funext fun z => expFun_eq z
  have hbig : 4 ≤ expRate n e s * Real.exp (-h) / 2 := by
    have h2 : 1 / 4 ≤ Real.exp (-h) := by
      have h3 : Real.exp h ≤ 4 := by
        have := Real.cosh_add_sinh h
        have := Real.sinh_lt_cosh h
        linarith
      rw [Real.exp_neg, one_div]
      gcongr
    have h4 : 32 ≤ expRate n e s := by
      rw [expRate]; nlinarith
    calc (4 : ℝ) = 32 * (1 / 4) / 2 := by norm_num
      _ ≤ _ := by gcongr
  have h2 := re_polar_exp_ge ha (m := p + 1) (J := J) (by omega) d.eq_sinh hbig
  rw [h1, polar_const_mul, Complex.re_ofReal_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hc.le)
  rw [Nat.add_sub_cancel, unitSize, ← hpv]
  set a := expRate n e s with hadef
  set X := Real.cosh h
  have h3 : a * X ≤ slopeSum (n - 1) e s * n := by
    rw [hadef, expRate]
    calc _ ≤ slopeSum (n - 1) e s * n / 2 * 2 := by gcongr
      _ = _ := by ring
  calc c * Real.exp (a * X) * X * p.factorial / a ^ p / (a * X) *
        (2 * Real.pi * (Real.exp (-4) / (4 * √(slopeSum (n - 1) e s * n))))
      = 2 * Real.pi * c * (p.factorial / a ^ (p + 1)) * Real.exp (a * X) *
        (Real.exp (-4) / (4 * √(slopeSum (n - 1) e s * n))) := by rw [pow_succ a p]; field_simp
    _ ≤ 2 * Real.pi * c * (p.factorial / a ^ (p + 1)) * Real.exp (a * X) *
        (Real.exp (-4) / (4 * √(a * X))) := by gcongr
    _ = _ := by ring

/-- The main term is larger than all errors. -/
theorem numbers (d : MidData n k e p J q s h) :
    24580 * (17164 * curvC) / slopeSum (n - 1) e s * (√p * Real.pi *
        √(Real.pi / (slopeSum (n - 1) e s * n / 80))) + 2 * Real.pi / (n : ℝ) ^ 2 + Real.pi / (n : ℝ) ^ 2 <
      2 * Real.pi * (Real.exp (-4) / (4 * √(slopeSum (n - 1) e s * n))) := by
  have hpi := Real.pi_pos
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have hn := d.n_big
  have hΛ := d.slope_big
  have hp := d.p_le'
  have hΛL := d.slope_bounds.2
  have hL := d.log_big
  have hLn : Real.log n ≤ n / 3 := by nlinarith [d.q_big, d.q_le]
  have hC : curvC = 1300000000 := by unfold curvC; norm_num
  set Λ := slopeSum (n - 1) e s
  have hn0 : (0 : ℝ) < n := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hR0 : 0 < √(Λ * n) := Real.sqrt_pos.2 (by positivity)
  have h1 : √(Real.pi / (Λ * n / 80)) ≤ 18 / √(Λ * n) := by
    rw [show Real.pi / (Λ * n / 80) = (80 * Real.pi) / (Λ * n) by field_simp, Real.sqrt_div (by positivity)]
    gcongr
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hsq : 10 ^ 29 ≤ √Λ := by
    rw [Real.le_sqrt (by norm_num) hΛ0.le]; linarith
  have h2 : √p / Λ ≤ 7 / 10 ^ 29 := by
    have h3 : √p ≤ 7 * √Λ := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hΛ0.le]; linarith
    calc √p / Λ ≤ 7 * √Λ / Λ := by gcongr
      _ = 7 / √Λ := by
        nth_rw 2 [← Real.mul_self_sqrt hΛ0.le]
        field_simp
      _ ≤ _ := by gcongr
  have h4 : 3 * Real.pi / (n : ℝ) ^ 2 ≤ 1 / 10 ^ 30 / √(Λ * n) := by
    rw [div_le_div_iff₀ (by positivity) hR0]
    have h5 : √(Λ * n) ≤ n := by
      rw [Real.sqrt_le_left hn0.le, sq]; gcongr; linarith
    calc 3 * Real.pi * √(Λ * n) ≤ 3 * 4 * n := by gcongr
      _ ≤ 1 / 10 ^ 30 * n * n := mul_le_mul_of_nonneg_right (by linarith) hn0.le
      _ = _ := by ring
  have h6 : 1 / 60 ≤ Real.exp (-4) := by
    have h7 : Real.exp 4 ≤ 60 := by
      have h8 := Real.exp_one_lt_d9
      calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 2.7182818286 ^ 4 := by gcongr
        _ ≤ 60 := by norm_num
    rw [Real.exp_neg, one_div]; gcongr
  have h9 : 24580 * (17164 * curvC) / Λ * (√p * Real.pi * √(Real.pi / (Λ * n / 80))) ≤
      1 / 10 ^ 8 / √(Λ * n) := by
    calc _ = 24580 * (17164 * curvC) * (√p / Λ) * Real.pi * √(Real.pi / (Λ * n / 80)) := by ring
      _ ≤ 24580 * (17164 * 1300000000) * (7 / 10 ^ 29) * 4 * (18 / √(Λ * n)) := by rw [hC]; gcongr
      _ = 24580 * (17164 * 1300000000) * (7 / 10 ^ 29) * 4 * 18 / √(Λ * n) := by ring
      _ ≤ _ := by gcongr; norm_num
  have h10 : 1 / 100 / √(Λ * n) ≤ 2 * Real.pi * (Real.exp (-4) / (4 * √(Λ * n))) := by
    have := Real.pi_gt_three
    calc 1 / 100 / √(Λ * n) ≤ 2 * 3 * (1 / 60) / 4 / √(Λ * n) :=
          div_le_div_of_nonneg_right (by norm_num) hR0.le
      _ ≤ 2 * Real.pi * Real.exp (-4) / 4 / √(Λ * n) := by gcongr
      _ = _ := by field_simp
  have h11 : 1 / 10 ^ 8 / √(Λ * n) + 1 / 10 ^ 30 / √(Λ * n) < 1 / 100 / √(Λ * n) := by
    rw [← add_div]; gcongr; norm_num
  have h12 : 2 * Real.pi / (n : ℝ) ^ 2 + Real.pi / (n : ℝ) ^ 2 = 3 * Real.pi / (n : ℝ) ^ 2 := by ring
  linarith

/-- Given the data of the saddle point, the coefficient is positive if `J` has the parity of the degree. -/
theorem coeff_pos (d : MidData n k e p J q s h) (hJ : J % 2 = gridDeg n e % 2) :
    0 < monicCoeff (2 * (p + 1 : ℕ) + 3) J (gridProd n e) := by
  refine monicCoeff_pos_of_polar h (by omega) ?_
  rw [polar_eq_two_half h (p + 1) J (continuous_prodFun n e) (prodFun_neg d.weight hJ)]
  have hs1 : s < 1 := by have := d.s_hi; norm_num at this; linarith
  have hW := wprodR_pos (N := n - 1) (e := e) hs1
  have ha := d.expRate_pos
  have hX := Real.cosh_pos h
  have hU : 0 < unitSize n e p s h / (expRate n e s * Real.cosh h) := by unfold unitSize; positivity
  have h1 := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans d.norm_half_sub_le)
  have h2 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans d.norm_exp_rest_le)
  have h3 := d.main_ge
  have h4 := mul_lt_mul_of_pos_left d.numbers hU
  rw [Complex.sub_re] at h1 h2
  rw [mul_add] at h4
  have h5 : (2 * halfPolar h (p + 1) (J + (p + 1)) (prodFun n e)).re =
      2 * (halfPolar h (p + 1) (J + (p + 1)) (prodFun n e)).re := by
    rw [Complex.mul_re]; simp
  rw [h5]
  linarith

end MidData

end SharpCriticalDimensionsStringResidues
