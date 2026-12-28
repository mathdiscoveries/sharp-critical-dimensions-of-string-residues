/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.MiddleData
public import SharpCriticalDimensionsStringResidues.NearRegion

/-!
# The comparison in the near region

For data as in `MidData`, `|θ| ≤ π` and `0 ≤ u ≤ 1` in the near region `IsNear`, the integrands of the contour formula
for the weighted product and for the exponential differ by at most `unitSize` times a constant times
`1 / slopeSum`, times a Lorentz function of the inner variable and a Gaussian in the angle.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Finset

/-- The rate `a` of the exponential `exp (a z)` that the weighted product is compared with. -/
def expRate (n : ℕ) (e : ℕ → ℕ) (s : ℝ) : ℝ := slopeSum (n - 1) e s * n / 2

/-- The rescaled inner variable `w = a cosh h (1 - u)`. -/
def innerVar (n : ℕ) (e : ℕ → ℕ) (s h u : ℝ) : ℝ := expRate n e s * Real.cosh h * (1 - u)

/-- The point `s = n (1 - z) / 2` that belongs to `z = u cosh (h + i θ)`. -/
def gridPoint (n : ℕ) (h θ u : ℝ) : ℂ := n / 2 * (1 - u * ell h θ)

/-- The common size of the integrands. -/
def unitSize (n : ℕ) (e : ℕ → ℕ) (p : ℕ) (s h : ℝ) : ℝ :=
  wprodR (n - 1) e s * Real.exp (p + 1) * Real.cosh h * p.factorial / expRate n e s ^ p

/-- The near region: both the angle and the inner variable are close to the peak. -/
def IsNear (n : ℕ) (e : ℕ → ℕ) (p : ℕ) (s h θ u : ℝ) : Prop :=
  n * (1 - Real.cos θ) ≤ cutK * slopeSum (n - 1) e s * (1 + |s|) ∧
    innerVar n e s h u ≤ p + 1 + cutK * slopeSum (n - 1) e s ^ 2 * (1 + |s|)

theorem ell_re (h θ : ℝ) : (ell h θ).re = Real.cosh h * Real.cos θ := by
  rw [ell, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [-Complex.ofReal_cosh, -Complex.ofReal_sinh, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem ell_im (h θ : ℝ) : (ell h θ).im = Real.sinh h * Real.sin θ := by
  rw [ell, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [-Complex.ofReal_cosh, -Complex.ofReal_sinh, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem gridPoint_re (n : ℕ) (h θ u : ℝ) :
    (gridPoint n h θ u).re = n / 2 * (1 - u * (Real.cosh h * Real.cos θ)) := by
  have : gridPoint n h θ u = ((n / 2 : ℝ) : ℂ) * (1 - (u : ℂ) * ell h θ) := by rw [gridPoint]; push_cast; rfl
  rw [this, Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul, ell_re, Complex.one_re]

theorem gridPoint_im (n : ℕ) (h θ u : ℝ) :
    (gridPoint n h θ u).im = -(n / 2 * (u * (Real.sinh h * Real.sin θ))) := by
  have : gridPoint n h θ u = ((n / 2 : ℝ) : ℂ) * (1 - (u : ℂ) * ell h θ) := by rw [gridPoint]; push_cast; rfl
  rw [this, Complex.im_ofReal_mul, Complex.sub_im, Complex.im_ofReal_mul, ell_im, Complex.one_im]
  ring

namespace MidData

variable {n k p J : ℕ} {e : ℕ → ℕ} {q s h : ℝ}

theorem expRate_pos (d : MidData n k e p J q s h) : 0 < expRate n e s := by
  have h1 := d.slope_big
  have h2 := d.n_big
  have h3 : 0 < slopeSum (n - 1) e s := by linarith
  have h4 : (0 : ℝ) < n := by linarith
  rw [expRate]; positivity

/-- The real part of the point, relative to `s`, in the variables of the peak. -/
theorem re_sub (d : MidData n k e p J q s h) (θ u : ℝ) : (gridPoint n h θ u).re - s =
    (innerVar n e s h u - (p + 1)) / slopeSum (n - 1) e s +
      n / 2 * (u * Real.cosh h * (1 - Real.cos θ)) := by
  have h1 := d.eq_cosh
  have h2 : 0 < slopeSum (n - 1) e s := by linarith [d.slope_big]
  rw [gridPoint_re, innerVar, expRate, ← h1]
  field_simp
  ring

/-- The prefactor of the integrand in the variables of the peak. -/
theorem prefactor (d : MidData n k e p J q s h) (u : ℝ) : Real.cosh h ^ (p + 1) * (1 - u) ^ p =
    Real.cosh h / expRate n e s ^ p * innerVar n e s h u ^ p := by
  have := d.expRate_pos
  rw [innerVar, mul_pow, mul_pow, pow_succ]
  field_simp

theorem innerVar_nonneg (d : MidData n k e p J q s h) {u : ℝ} (hu : u ≤ 1) : 0 ≤ innerVar n e s h u := by
  have := d.expRate_pos
  have := Real.cosh_pos h
  have : 0 ≤ 1 - u := by linarith
  rw [innerVar]; positivity

/-- In the near region `u` is at least one half. -/
theorem half_le (d : MidData n k e p J q s h) {θ u : ℝ} (hnear : IsNear n e p s h θ u) : 1 / 2 ≤ u := by
  by_contra hu
  have h1 := hnear.2
  have h2 := d.slope_bounds.2
  have h3 := d.slope_big
  have h4 := d.p_le'
  have h5 := d.T_le
  have h6 := d.q_big
  have h7 := d.log_big
  have h8 := Real.one_le_cosh h
  have hq1 := d.q_one
  set Λ := slopeSum (n - 1) e s
  have hΛ : 0 < Λ := by linarith
  have hn : (0 : ℝ) < n := by linarith [d.n_big]
  have h9 : Λ * n / 4 ≤ innerVar n e s h u := by
    rw [innerVar, expRate]
    calc Λ * n / 4 = Λ * n / 2 * 1 * (1 / 2) := by ring
      _ ≤ _ := by gcongr; linarith
  have hκ0 : 0 < cutK := by unfold cutK curvC; positivity
  have hκ : cutK ≤ 1 := by unfold cutK curvC; norm_num
  have h10 : cutK * Λ ^ 2 * (1 + |s|) ≤ Λ * (5 * Real.log n * q ^ 28) := by
    calc cutK * Λ ^ 2 * (1 + |s|) ≤ 1 * Λ ^ 2 * (2 * q ^ 28) := by gcongr
      _ = Λ * (2 * Λ * q ^ 28) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hΛ.le
  have h11 : Λ * n / 4 ≤ Λ * (41 + 5 * Real.log n * q ^ 28) := by linarith
  have h12 : (n : ℝ) / 4 ≤ 41 + 5 * Real.log n * q ^ 28 := by
    refine le_of_mul_le_mul_left ?_ hΛ
    linarith
  have h13 : 1000 * Real.log n ≤ q := by nlinarith
  have h14 : (1 : ℝ) ≤ q ^ 28 := one_le_pow₀ hq1
  have h15 : 1000 * Real.log n * q ^ 28 ≤ n := by
    calc 1000 * Real.log n * q ^ 28 ≤ q * q ^ 28 := by gcongr
      _ = q ^ 29 := by ring
      _ ≤ q ^ 32 := pow_le_pow_right₀ hq1 (by norm_num)
      _ = n := d.q_pow
  have h16 : Real.log n * 1 ≤ Real.log n * q ^ 28 := by gcongr
  linarith

/-- The size of the angular part of the exponent of the relative error. -/
theorem angular_error (d : MidData n k e p J q s h) {θ u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hnear : IsNear n e p s h θ u) {y : ℝ} (hy : y = slopeSum (n - 1) e s * n * (1 - Real.cos θ)) :
    curvSum (n - 1) e s * (2 * (n / 2 * (u * Real.cosh h * (1 - Real.cos θ))) ^ 2 +
      (n / 2 * (u * (Real.sinh h * Real.sin θ))) ^ 2) ≤ 125 * curvC / slopeSum (n - 1) e s * (y ^ 2 + y) ∧
    curvSum (n - 1) e s * (2 * (n / 2 * (u * Real.cosh h * (1 - Real.cos θ))) ^ 2 +
      (n / 2 * (u * (Real.sinh h * Real.sin θ))) ^ 2) ≤ y / 16 := by
  have h1 := hnear.1
  have hΛ := d.slope_big
  have hX := d.cosh_le_two
  have hX1 := Real.one_le_cosh h
  have hQ0 := d.curv_nonneg
  have hQ := d.curv
  have hQ1 := d.curv_le
  have hY := d.sinh_sq
  set Λ := slopeSum (n - 1) e s
  set Q := curvSum (n - 1) e s
  set T := 1 + |s|
  set v := 1 - Real.cos θ with hv
  have hn : (0 : ℝ) < n := by linarith [d.n_big]
  have hΛ0 : 0 < Λ := by linarith
  have hC : (0 : ℝ) < curvC := by unfold curvC; norm_num
  have hC' : curvC ≤ 10 ^ 10 := by unfold curvC; norm_num
  have hv0 : 0 ≤ v := by rw [hv]; linarith [Real.cos_le_one θ]
  have hsin : Real.sin θ ^ 2 ≤ 2 * v := by
    have := Real.sin_sq_add_cos_sq θ
    have h2 : Real.sin θ ^ 2 = v * (2 - v) := by rw [hv]; linarith [this, sq (Real.cos θ)]
    rw [h2]; nlinarith
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have h2 : (n / 2 * (u * Real.cosh h * v)) ^ 2 ≤ (n * v) ^ 2 := by
    have : n / 2 * (u * Real.cosh h * v) ≤ n / 2 * (1 * 2 * v) := by gcongr
    have h3 : n / 2 * (1 * 2 * v) = n * v := by ring
    rw [h3] at this
    exact pow_le_pow_left₀ (by positivity) this 2
  have h3 : (n / 2 * (u * (Real.sinh h * Real.sin θ))) ^ 2 ≤ 123 * T * (n * v) := by
    calc (n / 2 * (u * (Real.sinh h * Real.sin θ))) ^ 2 =
        n / 4 * u ^ 2 * (n * Real.sinh h ^ 2) * Real.sin θ ^ 2 := by ring
      _ ≤ n / 4 * 1 ^ 2 * (246 * T) * (2 * v) := by gcongr
      _ = _ := by ring
  have h4 : Q * (2 * (n / 2 * (u * Real.cosh h * v)) ^ 2 + (n / 2 * (u * (Real.sinh h * Real.sin θ))) ^ 2) ≤
      2 * Q * (n * v) ^ 2 + 123 * (Q * T) * (n * v) := by
    calc _ ≤ Q * (2 * (n * v) ^ 2 + 123 * T * (n * v)) := by gcongr
      _ = _ := by ring
  have hnv : n * v = y / Λ := by rw [hy]; field_simp
  have hnv0 : 0 ≤ n * v := by positivity
  constructor
  · refine h4.trans ?_
    calc 2 * Q * (n * v) ^ 2 + 123 * (Q * T) * (n * v) ≤ 2 * curvC * (n * v) ^ 2 + 123 * curvC * (n * v) := by gcongr
      _ = 2 * curvC / Λ * y ^ 2 * (1 / Λ) + 123 * curvC / Λ * y := by rw [hnv]; field_simp
      _ ≤ 2 * curvC / Λ * y ^ 2 * 1 + 123 * curvC / Λ * y := by
          have : 1 / Λ ≤ 1 := by rw [div_le_one hΛ0]; linarith
          gcongr
      _ ≤ _ := by
          have a1 : 0 ≤ curvC / Λ * y ^ 2 := by positivity
          have a2 : 0 ≤ curvC / Λ * y := by positivity
          have e1 : 2 * curvC / Λ * y ^ 2 * 1 + 123 * curvC / Λ * y =
            2 * (curvC / Λ * y ^ 2) + 123 * (curvC / Λ * y) := by ring
          have e2 : 125 * curvC / Λ * (y ^ 2 + y) = 125 * (curvC / Λ * y ^ 2) + 125 * (curvC / Λ * y) := by ring
          rw [e1, e2]; linarith
  · refine h4.trans ?_
    have h5 : 2 * Q * (n * v) ^ 2 ≤ y / 32 := by
      calc 2 * Q * (n * v) ^ 2 = 2 * Q * (n * v) * (n * v) := by ring
        _ ≤ 2 * Q * (cutK * Λ * T) * (n * v) := by gcongr
        _ = 2 * cutK * (Q * T) * (Λ * (n * v)) := by ring
        _ ≤ 2 * cutK * curvC * (Λ * (n * v)) := by
            have : 0 < cutK := by unfold cutK curvC; positivity
            gcongr
        _ = _ := by rw [hy]; unfold cutK; field_simp; ring
    have h6 : 123 * (Q * T) * (n * v) ≤ y / 32 := by
      calc 123 * (Q * T) * (n * v) ≤ 123 * 10 ^ 10 * (n * v) := by gcongr; linarith
        _ ≤ Λ / 32 * (n * v) := by gcongr; linarith
        _ = _ := by rw [hy]; ring
    linarith

/-- The comparison in the near region. -/
theorem near_pointwise (d : MidData n k e p J q s h) {θ u : ℝ} (hθ : |θ| ≤ Real.pi) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hnear : IsNear n e p s h θ u) :
    Real.cosh h ^ (p + 1) * (1 - u) ^ p * ‖wprod (n - 1) e (gridPoint n h θ u) -
      wprodR (n - 1) e s * Complex.exp (-(slopeSum (n - 1) e s) * (gridPoint n h θ u - s))‖ ≤
    unitSize n e p s h * (24580 * (17164 * curvC) / slopeSum (n - 1) e s *
      ((1 + ((innerVar n e s h u - p) / √p) ^ 2)⁻¹ * Real.exp (-(slopeSum (n - 1) e s * n / 80 * θ ^ 2)))) := by
  have hhalf := d.half_le hnear
  have hs1 : s < 1 := by have := d.s_hi; norm_num at this; linarith
  have hcmp := norm_wprod_sub_le (n - 1) e hs1 (gridPoint n h θ u)
  have hre := d.re_sub θ u
  have hang := d.angular_error hu0 hu1 hnear rfl
  have hw0 := d.innerVar_nonneg hu1
  have hpre := d.prefactor u
  have hW := wprodR_pos (N := n - 1) (e := e) hs1
  have hΛ := d.slope_big
  have hp41 := d.p_le'
  have hQ0 := d.curv_nonneg
  have hQT := d.curv
  have hQ1 := d.curv_le
  have ha := d.expRate_pos
  have hX1 := Real.one_le_cosh h
  have hn : (0 : ℝ) < n := by linarith [d.n_big]
  have hC : (0 : ℝ) < curvC := by unfold curvC; norm_num
  have hC' : curvC ≤ 10 ^ 10 := by unfold curvC; norm_num
  have hwn := hnear.2
  have hnorm : ‖gridPoint n h θ u - s‖ ^ 2 = ((gridPoint n h θ u).re - s) ^ 2 +
      (n / 2 * (u * (Real.sinh h * Real.sin θ))) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, gridPoint_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hpre, unitSize]
  set w := innerVar n e s h u
  set Λ := slopeSum (n - 1) e s with hΛd
  set Q := curvSum (n - 1) e s
  set v := 1 - Real.cos θ with hv
  set a := expRate n e s with had
  set W := wprodR (n - 1) e s
  have hΛ0 : 0 < Λ := by linarith
  have hv0 : 0 ≤ v := by rw [hv]; linarith [Real.cos_le_one θ]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast d.p_pos
  set y := Λ * n * v with hy
  have hy0 : 0 ≤ y := by positivity
  set A₁ := n / 2 * (u * Real.cosh h * v) with hA1
  set G := Q * (2 * A₁ ^ 2 + (n / 2 * (u * (Real.sinh h * Real.sin θ))) ^ 2) with hG
  have hD : Q * ‖gridPoint n h θ u - s‖ ^ 2 ≤ 2 * Q / Λ ^ 2 * (w - (p + 1)) ^ 2 + G := by
    rw [hnorm, hre, hG]
    have h1 : ((w - (p + 1)) / Λ + A₁) ^ 2 ≤ 2 * ((w - (p + 1)) / Λ) ^ 2 + 2 * A₁ ^ 2 := by
      nlinarith [sq_nonneg ((w - (p + 1)) / Λ - A₁)]
    calc _ ≤ Q * (2 * ((w - (p + 1)) / Λ) ^ 2 + 2 * A₁ ^ 2 + (n / 2 * (u * (Real.sinh h * Real.sin θ))) ^ 2) := by
          gcongr
      _ = _ := by rw [div_pow]; ring
  have h16 : 16 * (2 * Q / Λ ^ 2) * (p + |w - p|) ≤ 1 := by
    have h1 : |w - p| ≤ p + 1 + cutK * Λ ^ 2 * (1 + |s|) := by
      have h2 : 0 ≤ cutK * Λ ^ 2 * (1 + |s|) := by
        have : 0 < cutK := by unfold cutK curvC; positivity
        positivity
      rw [abs_le]; constructor <;> linarith
    calc 16 * (2 * Q / Λ ^ 2) * (p + |w - p|) ≤
        16 * (2 * Q / Λ ^ 2) * (82 * Λ + cutK * Λ ^ 2 * (1 + |s|)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2624 * Q / Λ + 32 * cutK * (Q * (1 + |s|)) := by field_simp; ring
      _ ≤ 2624 * 10 ^ 10 / 10 ^ 58 + 32 * cutK * curvC := by
          have : 0 < cutK := by unfold cutK curvC; positivity
          gcongr
          linarith
      _ ≤ 1 := by unfold cutK curvC; norm_num
  have hexp : Real.exp (-Λ * ((gridPoint n h θ u).re - s)) ≤
      Real.exp (p + 1) * (Real.exp (-w) * Real.exp (-(y / 4))) := by
    rw [← Real.exp_add, ← Real.exp_add, hre]
    refine Real.exp_le_exp.2 ?_
    have h1 : y / 4 ≤ Λ * A₁ := by
      calc y / 4 = Λ * (n / 2 * (1 / 2 * 1 * v)) := by rw [hy]; ring
        _ ≤ _ := by rw [hA1]; gcongr
    have h2 : -Λ * ((w - (p + 1)) / Λ + A₁) = -(w - (p + 1)) - Λ * A₁ := by field_simp; ring
    rw [h2]; linarith
  have hnb := near_bound d.p_pos (w := w) (ε := 2 * Q / Λ ^ 2) (y := y) (D := Q * ‖gridPoint n h θ u - s‖ ^ 2)
    (G := G) (A := 164 * curvC / Λ) (B := 125 * curvC / Λ) hw0 (by positivity) hy0 h16 hD (by positivity)
    hang.1 hang.2 (by positivity) (by
      calc 2 * (2 * Q / Λ ^ 2) * p ≤ 2 * (2 * curvC / Λ ^ 2) * (41 * Λ) := by gcongr; linarith
        _ = _ := by field_simp; ring)
  have hθy : Real.exp (-(y / 16)) ≤ Real.exp (-(Λ * n / 80 * θ ^ 2)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have := one_sub_cos_ge hθ
    calc Λ * n / 80 * θ ^ 2 = Λ * n * (θ ^ 2 / 5) / 16 := by ring
      _ ≤ _ := by rw [hy]; gcongr
  have hEr : 0 ≤ Real.exp (Q * ‖gridPoint n h θ u - s‖ ^ 2) - 1 := by
    have := Real.add_one_le_exp (Q * ‖gridPoint n h θ u - s‖ ^ 2)
    have : 0 ≤ Q * ‖gridPoint n h θ u - s‖ ^ 2 := by positivity
    linarith
  calc _ ≤ Real.cosh h / a ^ p * w ^ p * (W * Real.exp (-Λ * ((gridPoint n h θ u).re - s)) *
        (Real.exp (Q * ‖gridPoint n h θ u - s‖ ^ 2) - 1)) := by gcongr
    _ ≤ Real.cosh h / a ^ p * w ^ p * (W * (Real.exp (p + 1) * (Real.exp (-w) * Real.exp (-(y / 4)))) *
        (Real.exp (Q * ‖gridPoint n h θ u - s‖ ^ 2) - 1)) := by gcongr
    _ = Real.cosh h / a ^ p * W * Real.exp (p + 1) * (w ^ p * Real.exp (-w) * Real.exp (-(y / 4)) *
        (Real.exp (Q * ‖gridPoint n h θ u - s‖ ^ 2) - 1)) := by ring
    _ ≤ Real.cosh h / a ^ p * W * Real.exp (p + 1) * (p.factorial * (24580 * (164 * curvC / Λ + 136 * (125 * curvC / Λ)) *
        (1 + ((w - p) / √p) ^ 2)⁻¹ * Real.exp (-(Λ * n / 80 * θ ^ 2)))) := by
        refine mul_le_mul_of_nonneg_left (hnb.trans ?_) (by positivity)
        gcongr
    _ = _ := by field_simp; ring

end MidData

end SharpCriticalDimensionsStringResidues
