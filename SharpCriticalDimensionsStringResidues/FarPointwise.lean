/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.NearPointwise
public import SharpCriticalDimensionsStringResidues.FarBound

/-!
# The far region

For data as in `MidData`, at a point `θ`, `0 ≤ u ≤ 1` outside the near region `IsNear`, the integrand of the
exponential is at most `unitSize / (a cosh h n²)` in modulus, where `a = expRate`. The same bound holds for the
integrand of the weighted product if also `cos θ ≥ 0`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Finset

/-- The step to simple factors, for which `norm_wprod_one_le` is stated. The two end factors may have a
smaller multiplicity, and this costs the constant. -/
theorem norm_wprod_le_simple {n k : ℕ} {e : ℕ → ℕ} (he : IsWeight n k e) (hn : 10 ≤ n) {z : ℂ}
    (h1 : 2 ≤ z.re) (h2 : z.re ≤ n / 2) :
    ‖wprod (n - 1) e z‖ ≤ 4 * ‖wprod (n - 1) (fun _ => 1) z‖ ^ k := by
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
  set c : ℕ → ℝ := fun j => if j = n - 1 then 4 else 1 with hc
  have h3 : ∀ j ∈ Icc 1 (n - 1), ‖(1 - z / j : ℂ)‖ ^ e j ≤ c j * ‖(1 - z / j : ℂ)‖ ^ k := by
    intro j hj
    obtain ⟨b1, b2⟩ := he.bound j hj
    have hk := he.le_two
    have hx := norm_nonneg (1 - z / j : ℂ)
    by_cases hin : j ∈ Icc 2 (n - 2)
    · rw [he.inner j hin]
      have : c j = 1 := ite_eq_right (by rw [mem_Icc] at hin; omega)
      rw [this, one_mul]
    · rw [mem_Icc] at hj hin
      have hsplit : ‖(1 - z / j : ℂ)‖ ^ k = ‖(1 - z / j : ℂ)‖ ^ e j * ‖(1 - z / j : ℂ)‖ ^ (k - e j) := by
        rw [← pow_add, Nat.add_sub_cancel' b2]
      rcases (by omega : j = 1 ∨ j = n - 1) with h | h
      · have hc1 : c j = 1 := ite_eq_right (by omega)
        have hx1 : 1 ≤ ‖(1 - z / j : ℂ)‖ := by
          have := Complex.abs_re_le_norm (1 - z / j : ℂ)
          rw [h, Nat.cast_one, div_one, Complex.sub_re, Complex.one_re] at this
          rw [h, Nat.cast_one, div_one]
          rw [abs_of_nonpos (by linarith)] at this
          linarith
        rw [hc1, one_mul]
        exact pow_le_pow_right₀ hx1 b2
      · have hc1 : c j = 4 := ite_eq_left h
        have hx1 : 1 / 4 ≤ ‖(1 - z / j : ℂ)‖ := by
          have := (le_abs_self _).trans (Complex.abs_re_le_norm (1 - z / j : ℂ))
          refine le_trans ?_ this
          rw [Complex.sub_re, Complex.one_re, Complex.div_natCast_re, h, Nat.cast_sub (by omega), Nat.cast_one]
          have : z.re / ((n : ℝ) - 1) ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
          linarith
        rw [hc1, hsplit]
        have h4 : 1 / 4 ≤ ‖(1 - z / j : ℂ)‖ ^ (k - e j) := by
          rcases (by omega : k - e j = 0 ∨ k - e j = 1) with h5 | h5 <;> rw [h5]
          · norm_num
          · simpa using hx1
        nlinarith [pow_nonneg hx (e j)]
  have h4 : ∏ j ∈ Icc 1 (n - 1), c j = 4 := by
    rw [prod_eq_single (n - 1) (fun j _ hj => ite_eq_right hj)
      (fun h => absurd (mem_Icc.2 (by omega)) h)]
    exact ite_eq_left rfl
  rw [wprod, wprod, norm_prod, norm_prod]
  simp only [norm_pow]
  refine (prod_le_prod₀ (fun j _ => pow_nonneg (norm_nonneg _) _) h3).trans (le_of_eq ?_)
  rw [prod_mul_distrib, h4, ← prod_pow]
  simp

/-- The numbers of the far region when `σ` is at most `q^31`. -/
theorem far_number_small {n : ℕ} {q L σ r : ℝ} (hn : 10 ≤ n) (hq : q ^ 32 = n) (hL : L = Real.log n)
    (hLb : 10 ^ 60 ≤ L) (hq1 : 1 ≤ q) (hσ0 : 10 ^ 46 ≤ σ) (hσ : σ ≤ q ^ 31) (hr : r ≤ σ / 1600)
    {W₁ : ℝ} (hW0 : 1 ≤ W₁) (hW1 : W₁ ≤ 10 ^ 14 * σ ^ 2) :
    ((⌊σ⌋₊ : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ ⌊σ⌋₊ * Real.exp (2 * r * (1 + Real.log ((n - 1 : ℕ) : ℝ))) ≤
      Real.exp (-(3 * L * Real.log W₁ + 7 * L)) := by
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hp1 : (⌊σ⌋₊ : ℝ) ≤ σ := Nat.floor_le (by linarith)
  have hp2 : σ / 2 ≤ ⌊σ⌋₊ := by have := Nat.lt_floor_add_one σ; linarith
  set P := ⌊σ⌋₊
  have hP0 : (0 : ℝ) < P := by linarith
  have hlogN : Real.log ((n - 1 : ℕ) : ℝ) ≤ L := by
    rw [hL, hN]; exact Real.log_le_log (by linarith) (by linarith)
  have hq0 : 0 < q := by linarith
  have h1 : (P : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 2 / q := by
    rw [hN, div_le_div_iff₀ (by linarith) hq0]
    calc (P : ℝ) * q ≤ q ^ 31 * q := by gcongr; linarith
      _ = n := by rw [← hq]; ring
      _ ≤ _ := by linarith
  have h2 : Real.log ((P : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ -(L / 40) := by
    have h3 := Real.log_le_log (div_pos hP0 (by rw [hN]; linarith)) h1
    rw [Real.log_div (by norm_num) hq0.ne'] at h3
    have h4 : L = 32 * Real.log q := by rw [hL, ← hq, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have hW : Real.log W₁ ≤ σ / 1200 := by
    have h3 := Real.log_le_log (by linarith) hW1
    have h4 : (10 : ℝ) ^ 14 * σ ^ 2 = (10 ^ 12 * (σ / 10 ^ 5)) ^ 2 := by ring
    rw [h4, Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at h3
    have h5 := Real.log_le_self (show (0 : ℝ) ≤ 10 ^ 12 by norm_num)
    have h6 := Real.log_le_self (show (0 : ℝ) ≤ σ / 10 ^ 5 by positivity)
    push_cast at h3
    have h7 := h3.trans (mul_le_mul_of_nonneg_left (add_le_add h5 h6) (by norm_num : (0 : ℝ) ≤ 2))
    linarith
  have hx0 : 0 < (P : ℝ) / ((n - 1 : ℕ) : ℝ) := div_pos hP0 (by rw [hN]; linarith)
  rw [← Real.exp_log (pow_pos hx0 P), Real.log_pow, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h3 : (P : ℝ) * Real.log ((P : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ P * -(L / 40) := by gcongr
  have h4 : σ / 2 * (L / 40) ≤ P * (L / 40) := by gcongr
  have h5 : 2 * r * (1 + Real.log ((n - 1 : ℕ) : ℝ)) ≤ 2 * (σ / 1600) * (2 * L) := by
    have : 0 ≤ Real.log ((n - 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    gcongr; linarith
  have h6 : 3 * L * Real.log W₁ ≤ 3 * L * (σ / 1200) := by gcongr
  have h7 : 7 * L ≤ σ / 1000 * L := by gcongr; linarith
  linarith

/-- The numbers of the far region when `σ` is at least `q^31`. -/
theorem far_number_large {n : ℕ} {q L σ r : ℝ} (hn : 10 ^ 3 ≤ n) (hL : L = Real.log n)
    (hLb : 10 ^ 60 ≤ L) (hqL : 10 ^ 60 * L ^ 2 ≤ q) (hσ0 : q ^ 31 ≤ σ) (hσ : σ ≤ n / 2)
    (hr : r ≤ 12 * q ^ 30) {W₁ : ℝ} (hW0 : 1 ≤ W₁) (hW1 : W₁ ≤ (n : ℝ) ^ 2) :
    ((⌊σ⌋₊ : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ ⌊σ⌋₊ * Real.exp (2 * r * (1 + Real.log ((n - 1 : ℕ) : ℝ))) ≤
      Real.exp (-(3 * L * Real.log W₁ + 7 * L)) := by
  have hn' : (10 : ℝ) ^ 3 ≤ n := by exact_mod_cast hn
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hq1 : 1 ≤ q := by nlinarith
  have hq30 : 1 ≤ q ^ 30 := one_le_pow₀ hq1
  have hσ1 : 10 ^ 60 ≤ σ := by
    have : q ≤ q ^ 31 := le_self_pow₀ hq1 (by norm_num)
    nlinarith
  have hN : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hp1 : (⌊σ⌋₊ : ℝ) ≤ σ := Nat.floor_le (by linarith)
  have hp2 : σ / 2 ≤ ⌊σ⌋₊ := by have := Nat.lt_floor_add_one σ; linarith
  set P := ⌊σ⌋₊
  have hP0 : (0 : ℝ) < P := by linarith
  have hlogN : Real.log ((n - 1 : ℕ) : ℝ) ≤ L := by
    rw [hL, hN]; exact Real.log_le_log (by linarith) (by linarith)
  have hx0 : 0 < (P : ℝ) / ((n - 1 : ℕ) : ℝ) := div_pos hP0 (by rw [hN]; linarith)
  have h2 : Real.log ((P : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ -(4 / 10) := by
    have h3 := Real.log_le_sub_one_of_pos hx0
    have h4 : (P : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 6 / 10 := by
      rw [hN, div_le_iff₀ (by linarith)]; linarith
    linarith
  have hW : Real.log W₁ ≤ 2 * L := by
    have h3 := Real.log_le_log (by linarith) hW1
    rw [Real.log_pow] at h3
    push_cast at h3
    rw [hL]; exact h3
  rw [← Real.exp_log (pow_pos hx0 P), Real.log_pow, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h3 : (P : ℝ) * Real.log ((P : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ P * -(4 / 10) := by gcongr
  have h5 : 2 * r * (1 + Real.log ((n - 1 : ℕ) : ℝ)) ≤ 2 * (12 * q ^ 30) * (2 * L) := by
    have : 0 ≤ Real.log ((n - 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    gcongr; linarith
  have h6 : 3 * L * Real.log W₁ ≤ 3 * L * (2 * L) := by gcongr
  have h7 : 10 ^ 60 * L ^ 2 * q ^ 30 ≤ q ^ 31 := by
    calc 10 ^ 60 * L ^ 2 * q ^ 30 ≤ q * q ^ 30 := by gcongr
      _ = _ := by ring
  have h8 : L * q ^ 30 ≤ L ^ 2 * q ^ 30 := by gcongr
  have h9 : L ^ 2 * 1 ≤ L ^ 2 * q ^ 30 := by gcongr
  linarith

namespace MidData

variable {n k p J : ℕ} {e : ℕ → ℕ} {q s h : ℝ}

/-- The size of the point in the far region. -/
theorem far_size (d : MidData n k e p J q s h) {θ u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hfar : ¬ IsNear n e p s h θ u) :
    cutK * slopeSum (n - 1) e s * (1 + |s|) / 8 ≤ (gridPoint n h θ u).re ∧
    42 * (1 + |s|) ≤ (gridPoint n h θ u).re ∧
    innerVar n e s h u ≤ 2 * slopeSum (n - 1) e s * (gridPoint n h θ u).re ∧
    n * u * (1 - Real.cos θ) ≤ 4 * (gridPoint n h θ u).re ∧
    14 * Real.log n ≤ innerVar n e s h u +
      2 * (slopeSum (n - 1) e s * (n / 2 * (u * Real.cosh h * (1 - Real.cos θ)))) := by
  have hre := d.re_sub θ u
  have hΛ := d.slope_big
  have hΛL := d.slope_bounds
  have hp41 := d.p_le'
  have hT := d.T_le
  have hw0 := d.innerVar_nonneg hu1
  have hX1 := Real.one_le_cosh h
  have hnb := d.n_big
  have hLb := d.log_big
  have hqb := d.q_big
  have hq1 := d.q_one
  have hww : innerVar n e s h u = slopeSum (n - 1) e s * n / 2 * Real.cosh h * (1 - u) := rfl
  set Λ := slopeSum (n - 1) e s with hΛd
  set w := innerVar n e s h u
  set σ := (gridPoint n h θ u).re
  set T := 1 + |s| with hTd
  set v := 1 - Real.cos θ with hv
  set A₁ := n / 2 * (u * Real.cosh h * v) with hA1
  have hκ : cutK = 1 / 83200000000 := by unfold cutK curvC; norm_num
  have hΛ0 : 0 < Λ := by linarith
  have hn : (0 : ℝ) < n := by linarith
  have hv0 : 0 ≤ v := by rw [hv]; linarith [Real.cos_le_one θ]
  have hT1 : 1 ≤ T := by rw [hTd]; linarith [abs_nonneg s]
  have hsT : -T ≤ s ∧ s ≤ T := ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  have hA0 : 0 ≤ A₁ := by positivity
  have hpΛ : (p + 1 : ℝ) / Λ ≤ 41 := by rw [div_le_iff₀ hΛ0]; linarith
  have hpΛ0 : 0 ≤ (p + 1 : ℝ) / Λ := by positivity
  have hsub : (w - (p + 1)) / Λ = w / Λ - (p + 1) / Λ := by rw [sub_div]
  have hwΛ0 : 0 ≤ w / Λ := by positivity
  rw [hsub] at hre
  have hKT : 1000 * T ≤ cutK * Λ * T := by
    have : 1000 ≤ cutK * Λ := by rw [hκ]; linarith
    gcongr
  have hnT : 1000 * T + cutK * Λ * T ≤ n := by
    have h1 : cutK * Λ + 1000 ≤ q := by
      rw [hκ]
      nlinarith [hΛL.2]
    calc 1000 * T + cutK * Λ * T = (cutK * Λ + 1000) * T := by ring
      _ ≤ q * (2 * q ^ 28) := by gcongr
      _ = 2 * q ^ 29 := by ring
      _ ≤ q * q ^ 29 := by gcongr; nlinarith
      _ = q ^ 30 := by ring
      _ ≤ q ^ 32 := pow_le_pow_right₀ hq1 (by norm_num)
      _ = n := d.q_pow
  have hκΛ : 100 * Real.log n ≤ cutK * Λ ^ 2 := by
    have h1 : 2000 ≤ cutK * Λ := by rw [hκ]; linarith
    calc 100 * Real.log n ≤ 2000 * Λ := by linarith
      _ ≤ cutK * Λ * Λ := by gcongr
      _ = _ := by ring
  -- the three ways to be far
  have hcases : (cutK * Λ * T ≤ w / Λ - (p + 1) / Λ ∧ 14 * Real.log n ≤ w) ∨
      (cutK * Λ * T / 4 ≤ A₁ ∧ 14 * Real.log n ≤ 2 * (Λ * A₁)) ∨
      ((n : ℝ) / 4 ≤ w / Λ ∧ 14 * Real.log n ≤ w) := by
    rw [IsNear, not_and_or, not_le, not_le] at hfar
    rcases hfar with h1 | h1
    · rcases le_total (1 / 2) u with hu | hu
      · right; left
        have h2 : n * v / 4 ≤ A₁ := by
          calc n * v / 4 = n / 2 * (1 / 2 * 1 * v) := by ring
            _ ≤ _ := by rw [hA1]; gcongr
        have h3 : cutK * Λ * T / 4 ≤ A₁ := by linarith
        refine ⟨h3, ?_⟩
        have h4 : Λ * (cutK * Λ * T / 4) ≤ Λ * A₁ := by gcongr
        have h5 : cutK * Λ ^ 2 * 1 ≤ cutK * Λ ^ 2 * T := by
          have : 0 < cutK := by rw [hκ]; norm_num
          gcongr
        have h6 : Λ * (cutK * Λ * T / 4) = cutK * Λ ^ 2 * T / 4 := by ring
        linarith
      · right; right
        have h2 : Λ * (n / 4) ≤ w := by
          rw [hww]
          calc Λ * (n / 4) = Λ * n / 2 * 1 * (1 / 2) := by ring
            _ ≤ _ := by gcongr; linarith
        refine ⟨by rw [le_div_iff₀ hΛ0]; linarith, ?_⟩
        have h3 : Λ * 1000 ≤ Λ * (n / 4) := by gcongr; linarith
        linarith
    · left
      have h2 : Λ * (cutK * Λ * T) = cutK * Λ ^ 2 * T := by ring
      refine ⟨?_, ?_⟩
      · rw [← sub_div, le_div_iff₀ hΛ0]; linarith
      · have h5 : cutK * Λ ^ 2 * 1 ≤ cutK * Λ ^ 2 * T := by
          have : 0 < cutK := by rw [hκ]; norm_num
          gcongr
        have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        linarith
  have hσ1 : cutK * Λ * T / 8 ≤ σ ∧ 42 * T ≤ σ := by
    rcases hcases with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> constructor <;> linarith [hsT.1]
  have hwσ : w / Λ ≤ 2 * σ := by linarith [hsT.1]
  refine ⟨hσ1.1, hσ1.2, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hΛ0] at hwσ; linarith
  · have h1 : n * u * v ≤ 2 * A₁ := by
      calc n * u * v = 2 * (n / 2 * (u * 1 * v)) := by ring
        _ ≤ _ := by rw [hA1]; gcongr
    linarith [hsT.1]
  · have hΛA : 0 ≤ Λ * A₁ := by positivity
    rcases hcases with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ <;> linarith

/-- The factor that turns a pointwise bound into the size of the main term. -/
theorem rate_mul_le (d : MidData n k e p J q s h) :
    expRate n e s * Real.cosh h * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
  have h1 := d.cosh_le_two
  have h2 := d.slope_bounds.2
  have h3 := d.q_big
  have h4 := d.log_big
  have h5 := d.q_le
  have h6 := d.n_big
  have h7 := d.slope_big
  have hn : (0 : ℝ) < n := by linarith
  have h8 : slopeSum (n - 1) e s ≤ n := by nlinarith
  rw [expRate]
  calc slopeSum (n - 1) e s * n / 2 * Real.cosh h * (n : ℝ) ^ 2 ≤ n * n / 2 * 2 * (n : ℝ) ^ 2 := by gcongr
    _ = _ := by ring

/-- The exponential in the far region. -/
theorem far_exp (d : MidData n k e p J q s h) {θ u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hfar : ¬ IsNear n e p s h θ u) :
    Real.cosh h ^ (p + 1) * (1 - u) ^ p * (wprodR (n - 1) e s *
      Real.exp (-(slopeSum (n - 1) e s) * ((gridPoint n h θ u).re - s))) ≤
    unitSize n e p s h / (expRate n e s * Real.cosh h * (n : ℝ) ^ 2) := by
  have hs1 : s < 1 := by have := d.s_hi; norm_num at this; linarith
  have h1 := (d.far_size hu0 hu1 hfar).2.2.2.2
  have hW := wprodR_pos (N := n - 1) (e := e) hs1
  have ha := d.expRate_pos
  have hX := Real.cosh_pos h
  have hw0 := d.innerVar_nonneg hu1
  have hn : (0 : ℝ) < n := by linarith [d.n_big]
  have hΛ0 : 0 < slopeSum (n - 1) e s := by linarith [d.slope_big]
  have hR := d.rate_mul_le
  rw [d.prefactor, d.re_sub, unitSize]
  set w := innerVar n e s h u
  set Λ := slopeSum (n - 1) e s
  set a := expRate n e s
  set W := wprodR (n - 1) e s
  set A₁ := n / 2 * (u * Real.cosh h * (1 - Real.cos θ))
  have h2 : w ^ p ≤ p.factorial * (Real.exp p * Real.exp (w / 2)) := by
    have h3 := Real.pow_div_factorial_le_exp (w / 2) (by positivity) p
    rw [div_le_iff₀ (by positivity)] at h3
    have h4 : (2 : ℝ) ^ p ≤ Real.exp p := by
      have := Real.add_one_le_exp (1 : ℝ)
      calc (2 : ℝ) ^ p ≤ Real.exp 1 ^ p := by gcongr; linarith
        _ = _ := by rw [← Real.exp_nat_mul, mul_one]
    calc w ^ p = 2 ^ p * (w / 2) ^ p := by rw [← mul_pow]; congr 1; ring
      _ ≤ Real.exp p * (Real.exp (w / 2) * p.factorial) := by gcongr
      _ = _ := by ring
  have h3 : Real.exp (-Λ * ((w - (p + 1)) / Λ + A₁)) = Real.exp (p + 1) * (Real.exp (-w) * Real.exp (-(Λ * A₁))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  have h4 : Real.exp p * Real.exp (w / 2) * (Real.exp (-w) * Real.exp (-(Λ * A₁))) * (a * Real.cosh h * (n : ℝ) ^ 2) ≤ 1 := by
    have h5 : (n : ℝ) ^ 4 = Real.exp (4 * Real.log n) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hn]
    calc _ ≤ Real.exp p * Real.exp (w / 2) * (Real.exp (-w) * Real.exp (-(Λ * A₁))) * Real.exp (4 * Real.log n) := by
          rw [← h5]; gcongr
      _ = Real.exp (p + w / 2 + (-w + -(Λ * A₁)) + 4 * Real.log n) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have := d.p_le_log
          linarith
  rw [h3, le_div_iff₀ (by positivity)]
  calc Real.cosh h / a ^ p * w ^ p * (W * (Real.exp (p + 1) * (Real.exp (-w) * Real.exp (-(Λ * A₁))))) *
        (a * Real.cosh h * (n : ℝ) ^ 2)
      ≤ Real.cosh h / a ^ p * (p.factorial * (Real.exp p * Real.exp (w / 2))) *
        (W * (Real.exp (p + 1) * (Real.exp (-w) * Real.exp (-(Λ * A₁))))) * (a * Real.cosh h * (n : ℝ) ^ 2) := by gcongr
    _ = W * Real.exp (p + 1) * Real.cosh h * p.factorial / a ^ p *
        (Real.exp p * Real.exp (w / 2) * (Real.exp (-w) * Real.exp (-(Λ * A₁))) * (a * Real.cosh h * (n : ℝ) ^ 2)) := by
        field_simp
    _ ≤ W * Real.exp (p + 1) * Real.cosh h * p.factorial / a ^ p * 1 := by gcongr
    _ = _ := mul_one _

/-- The weighted product in the far region. -/
theorem far_prod (d : MidData n k e p J q s h) {θ u : ℝ} (hθ : 0 ≤ Real.cos θ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hfar : ¬ IsNear n e p s h θ u) :
    Real.cosh h ^ (p + 1) * (1 - u) ^ p * ‖wprod (n - 1) e (gridPoint n h θ u)‖ ≤
    unitSize n e p s h / (expRate n e s * Real.cosh h * (n : ℝ) ^ 2) := by
  have hs1 : s < 1 := by have := d.s_hi; norm_num at this; linarith
  obtain ⟨f1, f2, f3, f4, -⟩ := d.far_size hu0 hu1 hfar
  have hWge := wprodR_ge (N := n - 1) (by have := d.n_ge; omega)
    (fun j hj => (d.weight.bound j hj).2.trans d.weight.le_two) d.s_hi
  have ha := d.expRate_pos
  have hX := Real.cosh_pos h
  have hw0 := d.innerVar_nonneg hu1
  have hnb := d.n_big
  have hn : (0 : ℝ) < n := by linarith
  have hΛb := d.slope_big
  have hΛL := d.slope_bounds
  have hLb := d.log_big
  have hqb := d.q_big
  have hq1 := d.q_one
  have hR := d.rate_mul_le
  have hT := d.T_le
  have hY := d.sinh_sq
  have hκ : cutK = 1 / 83200000000 := by unfold cutK curvC; norm_num
  have hT1 : 1 ≤ 1 + |s| := by linarith [abs_nonneg s]
  have hσn : (gridPoint n h θ u).re ≤ n / 2 := by
    rw [gridPoint_re]
    have : 0 ≤ u * (Real.cosh h * Real.cos θ) := by positivity
    nlinarith
  have hσ00 : 0 ≤ (gridPoint n h θ u).re := by linarith
  have hv0 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have hsin : Real.sin θ ^ 2 ≤ 2 * (1 - Real.cos θ) := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hr2 : |(gridPoint n h θ u).im| ^ 2 = n / 4 * u ^ 2 * (n * Real.sinh h ^ 2) * Real.sin θ ^ 2 := by
    rw [sq_abs, gridPoint_im]; ring
  have hr1 : |(gridPoint n h θ u).im| ^ 2 ≤ 492 * (1 + |s|) * (gridPoint n h θ u).re := by
    rw [hr2]
    calc n / 4 * u ^ 2 * (n * Real.sinh h ^ 2) * Real.sin θ ^ 2 ≤
        n / 4 * u ^ 2 * (246 * (1 + |s|)) * (2 * (1 - Real.cos θ)) := by gcongr
      _ = 123 * (1 + |s|) * (n * u * (1 - Real.cos θ)) * u := by ring
      _ ≤ 123 * (1 + |s|) * (4 * (gridPoint n h θ u).re) * 1 := by gcongr
      _ = _ := by ring
  have hr3 : |(gridPoint n h θ u).im| ≤ 12 * q ^ 30 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [hr2]
    calc n / 4 * u ^ 2 * (n * Real.sinh h ^ 2) * Real.sin θ ^ 2 ≤
        n / 4 * 1 ^ 2 * (246 * (2 * q ^ 28)) * 1 := by
          have h1 : n * Real.sinh h ^ 2 ≤ 246 * (2 * q ^ 28) := hY.trans (by gcongr)
          have h2 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
          gcongr
      _ = 123 * q ^ 60 := by rw [← d.q_pow]; ring
      _ ≤ 144 * q ^ 60 := by gcongr; norm_num
      _ = _ := by ring
  set σ := (gridPoint n h θ u).re with hσd
  set r := |(gridPoint n h θ u).im| with hrd
  rw [d.prefactor, unitSize]
  set w := innerVar n e s h u
  set Λ := slopeSum (n - 1) e s
  set a := expRate n e s
  set W := wprodR (n - 1) e s
  set L := Real.log n with hLd
  have hr0 : 0 ≤ r := abs_nonneg _
  have hΛ0 : 0 < Λ := by linarith
  have hσΛ : Λ / 665600000000 ≤ σ := by
    refine le_trans ?_ f1
    rw [hκ]
    have : Λ * 1 ≤ Λ * (1 + |s|) := by gcongr
    linarith
  have hσ46 : 10 ^ 46 ≤ σ := by linarith
  set W₁ := 5 * L * σ with hW1d
  have hwW : w ≤ W₁ := by
    refine f3.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hσ00
  have hW1 : 1 ≤ W₁ := by
    rw [hW1d]
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ _ := by gcongr <;> linarith
  -- the bound for the product with simple factors
  have hB : ((⌊σ⌋₊ : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ ⌊σ⌋₊ * Real.exp (2 * r * (1 + Real.log ((n - 1 : ℕ) : ℝ))) ≤
      Real.exp (-(3 * L * Real.log W₁ + 7 * L)) := by
    rcases le_total σ (q ^ 31) with hσq | hσq
    · refine far_number_small d.n_ge d.q_pow hLd hLb hq1 hσ46 hσq ?_ hW1 ?_
      · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        refine hr1.trans ?_
        have h1 : (1 + |s|) * Λ ≤ 665600000000 * σ := by
          rw [hκ] at f1; linarith
        have h2 : (1 + |s|) * (492 * 1600 ^ 2) ≤ σ := by
          have h3 : (1 + |s|) * (665600000000 * (492 * 1600 ^ 2)) ≤ (1 + |s|) * Λ := by gcongr; linarith
          linarith
        calc 492 * (1 + |s|) * σ = (1 + |s|) * (492 * 1600 ^ 2) * σ / 1600 ^ 2 := by ring
          _ ≤ σ * σ / 1600 ^ 2 := by gcongr
          _ = _ := by ring
      · rw [hW1d]
        calc 5 * L * σ ≤ 10 ^ 14 * σ * σ := mul_le_mul_of_nonneg_right (by linarith) hσ00
          _ = _ := by ring
    · refine far_number_large (by have : (10 ^ 3 : ℝ) ≤ n := by linarith
                                  exact_mod_cast this) hLd hLb hqb hσq hσn hr3 hW1 ?_
      have h1 : 5 * L ≤ n := by
        have := d.q_le
        nlinarith
      rw [hW1d, sq]
      gcongr; linarith
  have hsimple := norm_wprod_one_le (N := n - 1) (by have := d.n_ge; omega) (s := gridPoint n h θ u)
    (by rw [← hσd]; linarith) (by
      rw [← hσd, Nat.cast_sub (by have := d.n_ge; omega), Nat.cast_one]; linarith)
  rw [← hσd, ← hrd] at hsimple
  have hP := hsimple.trans hB
  have hle1 : Real.exp (-(3 * L * Real.log W₁ + 7 * L)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := Real.log_nonneg hW1
    have : 0 ≤ 3 * L * Real.log W₁ := by positivity
    linarith
  have hprod : ‖wprod (n - 1) e (gridPoint n h θ u)‖ ≤ 4 * Real.exp (-(3 * L * Real.log W₁ + 7 * L)) := by
    refine (norm_wprod_le_simple d.weight d.n_ge (by rw [← hσd]; linarith) hσn).trans ?_
    gcongr
    calc ‖wprod (n - 1) (fun _ => 1) (gridPoint n h θ u)‖ ^ k ≤
        Real.exp (-(3 * L * Real.log W₁ + 7 * L)) ^ k := by gcongr
      _ ≤ _ := pow_le_of_le_one (Real.exp_pos _).le hle1 (by have := d.weight.one_le; omega)
  have hwp : w ^ p ≤ Real.exp (3 * L * Real.log W₁) := by
    calc w ^ p ≤ W₁ ^ p := by gcongr
      _ = Real.exp (p * Real.log W₁) := by
          rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
      _ ≤ _ := by
          have := Real.log_nonneg hW1
          have := d.p_le_log
          gcongr; linarith
  have hmain : w ^ p * ‖wprod (n - 1) e (gridPoint n h θ u)‖ * (n : ℝ) ^ 4 ≤ W := by
    have h5 : (n : ℝ) ^ 6 = Real.exp (6 * L) := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hn]
    have h6 : 4 * (10 : ℝ) ^ 8 ≤ Real.exp L := by have := Real.add_one_le_exp L; linarith
    have h7 : w ^ p * ‖wprod (n - 1) e (gridPoint n h θ u)‖ ≤ 4 * Real.exp (-(7 * L)) := by
      calc _ ≤ Real.exp (3 * L * Real.log W₁) * (4 * Real.exp (-(3 * L * Real.log W₁ + 7 * L))) := by gcongr
        _ = 4 * (Real.exp (3 * L * Real.log W₁) * Real.exp (-(3 * L * Real.log W₁ + 7 * L))) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    refine le_trans ?_ hWge
    rw [le_div_iff₀ (by
      have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by have := d.n_ge; omega : 0 < n - 1)
      positivity)]
    calc _ ≤ 4 * Real.exp (-(7 * L)) * (n : ℝ) ^ 4 * (10 ^ 8 * (n : ℝ) ^ 2) := by
          gcongr
          exact Nat.sub_le n 1
      _ = 4 * 10 ^ 8 * (Real.exp (-(7 * L)) * (n : ℝ) ^ 6) := by ring
      _ ≤ Real.exp L * (Real.exp (-(7 * L)) * Real.exp (6 * L)) := by rw [h5]; gcongr
      _ = 1 := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf; simp
  have hW0 : 0 < W := wprodR_pos hs1
  rw [le_div_iff₀ (by positivity)]
  calc Real.cosh h / a ^ p * w ^ p * ‖wprod (n - 1) e (gridPoint n h θ u)‖ * (a * Real.cosh h * (n : ℝ) ^ 2)
      ≤ Real.cosh h / a ^ p * w ^ p * ‖wprod (n - 1) e (gridPoint n h θ u)‖ * (n : ℝ) ^ 4 := by gcongr
    _ = Real.cosh h / a ^ p * (w ^ p * ‖wprod (n - 1) e (gridPoint n h θ u)‖ * (n : ℝ) ^ 4) := by ring
    _ ≤ Real.cosh h / a ^ p * W := by gcongr
    _ = W * 1 * Real.cosh h * 1 / a ^ p := by ring
    _ ≤ _ := by
        have h1 : (1 : ℝ) ≤ Real.exp (p + 1) := Real.one_le_exp (by positivity)
        have h2 : (1 : ℝ) ≤ p.factorial := by exact_mod_cast Nat.factorial_pos p
        gcongr

end MidData

end SharpCriticalDimensionsStringResidues
