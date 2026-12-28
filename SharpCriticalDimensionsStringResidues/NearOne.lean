/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.GegenbauerODE
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Gegenbauer polynomials near `x = 1`

This is Lemma 2.2 of the written proof, for `c_J(x) = C_J^{(lam)}(x) / C_J^{(lam)}(1)`. Put
`K = 2 J (J + 2 lam) / (2 lam + 1)`. Let `lam ≥ 3/2`, `J ≥ 1` and `1/2 ≤ x₀ < 1`, with
`K (1 - x²) ≤ (2 lam + 1) (x - 1/2)` on `[x₀, 1]`. Then `c_J(x) ≥ e^(-K (1 - x))` and `c_J'(x) ≥ (K / 2) c_J(x)` on
`[x₀, 1]`. For `lam > 0` one has `|c_J'| ≤ K / 2` on `[-1, 1]`. The bounds on `[x₀, 1]` come from integrating factors,
not from the Riccati equation.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial Filter Topology

/-- (F4) of the written proof: the derivative of `C_{J+1}^{(lam)}` is `2 lam` times `C_J^{(lam+1)}`. -/
theorem derivative_gegenbauer (lam : ℝ) (J : ℕ) :
    derivative (gegenbauer lam (J + 1)) = C (2 * lam) * gegenbauer (lam + 1) J := by
  induction J using Nat.strong_induction_on with
  | _ J ih =>
    match J with
    | 0 => simp [gegenbauer]
    | 1 =>
      have h := (gegenbauer_deriv_rel lam 1).1
      rw [h]
      refine Polynomial.funext fun x => ?_
      simp [gegenbauer]
      ring
    | J + 2 =>
      have hJ : (C ((J : ℝ) + 2) : ℝ[X]) ≠ 0 := C_ne_zero.2 (by positivity)
      refine mul_left_cancel₀ hJ ?_
      have h1 := gegenbauer_rec (lam + 1) J
      have h2 := ih (J + 1) (by omega)
      have h3 := ih J (by omega)
      have a1 := gegenbauer_deriv_rel lam (J + 1)
      have a2 := gegenbauer_deriv_rel lam (J + 2)
      rw [mul_left_comm, h1]
      simp only [map_add, map_mul, C_1, Nat.cast_add, Nat.cast_one, C_ofNat, map_natCast,
        Nat.cast_ofNat] at *
      linear_combination ((J : ℝ[X]) + 2) * a2.1 - ((J : ℝ[X]) + 2 + 2 * C lam) * a1.2
        + 2 * ((J : ℝ[X]) + 2 + C lam) * X * h2 - ((J : ℝ[X]) + 2 + 2 * C lam) * h3

/-- `c_J = C_J^{(lam)} / C_J^{(lam)}(1)`. -/
def normGeg (lam : ℝ) (J : ℕ) : ℝ[X] := C (gegenbauerOne lam J)⁻¹ * gegenbauer lam J

/-- `K = 2 J (J + 2 lam) / (2 lam + 1)`. -/
def slopeK (lam : ℝ) (J : ℕ) : ℝ := 2 * ((J : ℝ) * (J + 2 * lam)) / (2 * lam + 1)

theorem normGeg_eval_one {lam : ℝ} (h : 0 < lam) (J : ℕ) : (normGeg lam J).eval 1 = 1 := by
  rw [normGeg, eval_mul, eval_C, gegenbauer_eval_one, inv_mul_cancel₀ (gegenbauerOne_pos h J).ne']

theorem abs_normGeg_le {lam : ℝ} (h : 0 < lam) (J : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(normGeg lam J).eval x| ≤ 1 := by
  have h1 := gegenbauerOne_pos h J
  rw [normGeg, eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.2 h1), inv_mul_le_iff₀ h1, mul_one]
  exact abs_gegenbauer_le h J hx

theorem normGeg_ode {lam : ℝ} (h : 0 < lam) (J : ℕ) (x : ℝ) :
    (1 - x ^ 2) * (derivative (derivative (normGeg lam J))).eval x =
      (2 * lam + 1) * (x * (derivative (normGeg lam J)).eval x
        - slopeK lam J / 2 * (normGeg lam J).eval x) := by
  have h1 := congrArg (eval x) (gegenbauer_ode lam J)
  have h2 : (2 * lam + 1) * (slopeK lam J / 2) = (J : ℝ) * (J + 2 * lam) := by
    rw [slopeK]; field_simp
  simp only [normGeg, derivative_C_mul, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C]
    at h1 ⊢
  linear_combination (gegenbauerOne lam J)⁻¹ * h1
    + (gegenbauerOne lam J)⁻¹ * eval x (gegenbauer lam J) * h2

theorem normGeg_deriv_one {lam : ℝ} (h : 0 < lam) (J : ℕ) :
    (derivative (normGeg lam J)).eval 1 = slopeK lam J / 2 := by
  have h1 := normGeg_ode h J 1
  rw [normGeg_eval_one h] at h1
  have h2 : (2 * lam + 1) * ((derivative (normGeg lam J)).eval 1 - slopeK lam J / 2) = 0 := by
    linarith
  have := (mul_eq_zero.1 h2).resolve_left (by positivity)
  linarith

theorem abs_normGeg_deriv_le {lam : ℝ} (h : 0 < lam) (J : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(derivative (normGeg lam J)).eval x| ≤ slopeK lam J / 2 := by
  have h1 := gegenbauerOne_pos h J
  rcases J with _ | J
  · simp [normGeg, gegenbauer, slopeK]
  have h3 := gegenbauerOne_pos (show 0 < lam + 1 by linarith) J
  have e : ∀ y : ℝ, (derivative (normGeg lam (J + 1))).eval y =
      (gegenbauerOne lam (J + 1))⁻¹ * (2 * lam) * (gegenbauer (lam + 1) J).eval y := fun y => by
    rw [normGeg, derivative_C_mul, derivative_gegenbauer]
    simp only [eval_mul, eval_C]
    ring
  rw [← normGeg_deriv_one h, e, e, gegenbauer_eval_one, abs_mul,
    abs_of_pos (show 0 < (gegenbauerOne lam (J + 1))⁻¹ * (2 * lam) by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_gegenbauer_le (by linarith) J hx) (by positivity)

/-- The integrating-factor argument for both bounds of `normGeg_bounds_of_nonneg`. -/
theorem nonneg_of_deriv_le {a c : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c) (u : ℝ[X]) (h1 : 0 ≤ u.eval 1)
    (h : ∀ x ∈ Set.Ico c 1, (1 - x ^ 2) * (derivative u).eval x ≤ 2 * a * u.eval x) :
    ∀ x ∈ Set.Icc c 1, 0 ≤ u.eval x := by
  -- `μ = ((1 - x) / (1 + x)) ^ a`
  set m : ℝ → ℝ := fun x => ((1 - x) / (1 + x)) ^ a with hm
  have hcont : ContinuousOn (fun x => m x * u.eval x) (Set.Icc c 1) := by
    refine ContinuousOn.mul (ContinuousOn.rpow_const ?_ fun x _ => Or.inr (by linarith))
      u.continuous.continuousOn
    exact (continuousOn_const.sub continuousOn_id).div (continuousOn_const.add continuousOn_id)
      fun x hx => by have := hx.1; change 1 + x ≠ 0; linarith
  have hanti : AntitoneOn (fun x => m x * u.eval x) (Set.Icc c 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc c 1) hcont (fun x hx => ?_) fun x hx => ?_ <;>
    rw [interior_Icc] at hx <;>
    have h2 : 0 < 1 - x := by linarith [hx.2]
    all_goals
      have h3 : 0 < 1 + x := by linarith [hx.1]
      have h4 : HasDerivAt (fun x : ℝ => (1 - x) / (1 + x)) (-2 / (1 + x) ^ 2) x := by
        have := ((hasDerivAt_id x).const_sub 1).div ((hasDerivAt_id x).const_add 1) h3.ne'
        refine this.congr_deriv ?_
        change (-1 * (1 + x) - (1 - x) * 1) / (1 + x) ^ 2 = _
        ring
      have h5 := (h4.rpow_const (p := a) (Or.inl (div_pos h2 h3).ne')).mul (u.hasDerivAt x)
    · exact h5.differentiableAt.differentiableWithinAt
    · rw [show (fun x => m x * u.eval x) = (fun y => ((1 - y) / (1 + y)) ^ a) * fun x => eval x u
        from rfl, h5.deriv]
      have h6 := h x ⟨hx.1.le, hx.2⟩
      have h7 : ((1 - x) / (1 + x)) ^ a = ((1 - x) / (1 + x)) ^ (a - 1) * ((1 - x) / (1 + x)) := by
        rw [← Real.rpow_add_one (div_pos h2 h3).ne', sub_add_cancel]
      have h8 : 0 ≤ ((1 - x) / (1 + x)) ^ (a - 1) := Real.rpow_nonneg (div_pos h2 h3).le _
      have e : -2 / (1 + x) ^ 2 * a * ((1 - x) / (1 + x)) ^ (a - 1) * u.eval x +
          ((1 - x) / (1 + x)) ^ a * (derivative u).eval x =
          ((1 - x) / (1 + x)) ^ (a - 1) * (((1 - x ^ 2) * (derivative u).eval x
            - 2 * a * u.eval x) / (1 + x) ^ 2) := by
        rw [h7]; field_simp; ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos h8
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  intro x hx
  rcases hx.2.eq_or_lt with rfl | hx1
  · exact h1
  have h2 : 0 < m x := Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith [hx.1])) _
  have h3 := hanti hx (Set.right_mem_Icc.2 (hx.1.trans hx.2)) hx.2
  have h4 : m 1 * u.eval 1 = 0 := by
    simp only [hm]
    rw [sub_self, zero_div, Real.zero_rpow (by linarith), zero_mul]
  simp only [h4] at h3
  exact nonneg_of_mul_nonneg_right h3 h2

/-- The two bounds on an interval where `c_J` and `c_J'` are nonnegative. -/
theorem normGeg_bounds_of_nonneg {lam c : ℝ} (h : 3 / 2 ≤ lam) {J : ℕ} (hc : 1 / 2 ≤ c) (hc1 : c < 1)
    (hK : ∀ x ∈ Set.Icc c 1, slopeK lam J * (1 - x ^ 2) ≤ (2 * lam + 1) * (x - 1 / 2))
    (h0 : ∀ x ∈ Set.Icc c 1, 0 ≤ (derivative (normGeg lam J)).eval x) :
    ∀ x ∈ Set.Icc c 1, slopeK lam J / 2 * (normGeg lam J).eval x ≤ (derivative (normGeg lam J)).eval x ∧
      (derivative (normGeg lam J)).eval x ≤ slopeK lam J * (normGeg lam J).eval x := by
  have hl : 0 < lam := by linarith
  have hk0 : 0 ≤ slopeK lam J := by unfold slopeK; positivity
  have e1 := normGeg_eval_one hl J
  have e2 := normGeg_deriv_one hl J
  set y := normGeg lam J with hy
  set K := slopeK lam J with hKdef
  intro x hx
  constructor
  · have := nonneg_of_deriv_le (a := lam + 1 / 2) (by linarith) (by linarith)
      (derivative y - C (K / 2) * y) (by simp [e1, e2]) (fun z hz => ?_) x hx
    · simpa using this
    · have ode := normGeg_ode hl J z
      rw [← hy, ← hKdef] at ode
      have hd := h0 z ⟨hz.1, hz.2.le⟩
      have hz1 := hz.2
      have hz0 := hz.1
      simp only [derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C]
      have p1 : 0 ≤ (2 * lam + 1) * (1 - z) * (derivative y).eval z :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hd
      have p2 : 0 ≤ K / 2 * (1 - z ^ 2) * (derivative y).eval z :=
        mul_nonneg (mul_nonneg (by linarith) (by nlinarith)) hd
      nlinarith
  · have := nonneg_of_deriv_le (a := lam / 2 + 1 / 4) (by linarith) (by linarith)
      (C K * y - derivative y) (by simp [e1, e2]; linarith) (fun z hz => ?_) x hx
    · simpa using this
    · have ode := normGeg_ode hl J z
      rw [← hy, ← hKdef] at ode
      have hd := h0 z ⟨hz.1, hz.2.le⟩
      simp only [derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C]
      have p1 : 0 ≤ ((2 * lam + 1) * (z - 1 / 2) - K * (1 - z ^ 2)) * (derivative y).eval z :=
        mul_nonneg (by linarith [hK z ⟨hz.1, hz.2.le⟩]) hd
      nlinarith

/-- The growth bound that replaces the exponential estimate for `c_J(1 - 2 / n)`. -/
theorem exp_le_of_deriv_le {y : ℝ[X]} {K c : ℝ} (h1 : y.eval 1 = 1)
    (h : ∀ x ∈ Set.Icc c 1, (derivative y).eval x ≤ K * y.eval x) :
    ∀ x ∈ Set.Icc c 1, Real.exp (-(K * (1 - x))) ≤ y.eval x := by
  have hd : ∀ x, HasDerivAt (fun x => y.eval x * Real.exp (K * (1 - x)))
      ((derivative y).eval x * Real.exp (K * (1 - x)) +
        y.eval x * (Real.exp (K * (1 - x)) * (K * -1))) x := fun x =>
    (y.hasDerivAt x).mul (((hasDerivAt_id x).const_sub 1).const_mul K).exp
  have hanti : AntitoneOn (fun x => y.eval x * Real.exp (K * (1 - x))) (Set.Icc c 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc c 1)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have h2 := h x ⟨hx.1.le, hx.2.le⟩
    have h3 := Real.exp_pos (K * (1 - x))
    nlinarith
  intro x hx
  have h2 := hanti hx (Set.right_mem_Icc.2 (hx.1.trans hx.2)) hx.2
  simp only [h1, sub_self, mul_zero, Real.exp_zero, mul_one] at h2
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  exact h2

/-- Lemma 2.2 of the written proof on an interval `[c, 1]`. -/
theorem normGeg_near_one {lam c : ℝ} (h : 3 / 2 ≤ lam) {J : ℕ} (hJ : 1 ≤ J) (hc : 1 / 2 ≤ c)
    (hc1 : c < 1)
    (hK : ∀ x ∈ Set.Icc c 1, slopeK lam J * (1 - x ^ 2) ≤ (2 * lam + 1) * (x - 1 / 2)) :
    ∀ x ∈ Set.Icc c 1, Real.exp (-(slopeK lam J * (1 - x))) ≤ (normGeg lam J).eval x ∧
      slopeK lam J / 2 * (normGeg lam J).eval x ≤ (derivative (normGeg lam J)).eval x := by
  have hl : 0 < lam := by linarith
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hk0 : 0 < slopeK lam J := by unfold slopeK; positivity
  have key : ∀ t ∈ Set.Icc c 1, t < 1 → (∀ x ∈ Set.Icc t 1, 0 ≤ (derivative (normGeg lam J)).eval x) →
      ∀ x ∈ Set.Icc t 1, Real.exp (-(slopeK lam J * (1 - x))) ≤ (normGeg lam J).eval x ∧
        slopeK lam J / 2 * (normGeg lam J).eval x ≤ (derivative (normGeg lam J)).eval x := by
    intro t ht ht1 h0 x hx
    have hb := normGeg_bounds_of_nonneg h (hc.trans ht.1) ht1
      (fun x hx => hK x ⟨ht.1.trans hx.1, hx.2⟩) h0
    exact ⟨exp_le_of_deriv_le (normGeg_eval_one hl J) (fun x hx => (hb x hx).2) x hx, (hb x hx).1⟩
  refine key c (Set.left_mem_Icc.2 hc1.le) hc1 ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀, hneg⟩ := hcon
  set S : Set ℝ := Set.Icc c 1 ∩ {x | (derivative (normGeg lam J)).eval x ≤ 0} with hS
  have hScomp : IsCompact S := isCompact_Icc.inter_right
    (isClosed_le (derivative (normGeg lam J)).continuous continuous_const)
  obtain ⟨t, htS, htmax⟩ := hScomp.exists_isGreatest ⟨x₀, hx₀, hneg.le⟩
  have hone : 0 < (derivative (normGeg lam J)).eval 1 := by
    rw [normGeg_deriv_one hl]; linarith
  have ht1 : t < 1 := lt_of_le_of_ne htS.1.2 fun he => by
    have := htS.2
    rw [he] at this
    exact absurd hone (not_lt.2 this)
  have hpos : ∀ x ∈ Set.Ioc t 1, 0 < (derivative (normGeg lam J)).eval x := fun x hx => by
    by_contra hx0
    exact absurd (htmax ⟨⟨htS.1.1.trans hx.1.le, hx.2⟩, not_lt.1 hx0⟩) (not_le.2 hx.1)
  have ht0 : 0 ≤ (derivative (normGeg lam J)).eval t := by
    have h1 : Tendsto (fun x => (derivative (normGeg lam J)).eval x) (𝓝[>] t)
        (𝓝 ((derivative (normGeg lam J)).eval t)) :=
      ((derivative (normGeg lam J)).continuous.tendsto t).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioc_mem_nhdsGT ht1] with x hx
    exact (hpos x hx).le
  have hb := key t htS.1 ht1 (fun x hx => by
    rcases hx.1.eq_or_lt with rfl | h2
    · exact ht0
    · exact (hpos x ⟨h2, hx.2⟩).le) t (Set.left_mem_Icc.2 ht1.le)
  have h2 : 0 < (normGeg lam J).eval t := (Real.exp_pos _).trans_le hb.1
  have h3 := htS.2
  have h4 : 0 < slopeK lam J / 2 * (normGeg lam J).eval t := by positivity
  exact absurd (h4.trans_le hb.2) (not_lt.2 h3)

end SharpCriticalDimensionsStringResidues
