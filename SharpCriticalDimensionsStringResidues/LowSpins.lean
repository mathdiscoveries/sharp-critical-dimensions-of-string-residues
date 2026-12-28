/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.Tail

/-!
# Low spins: the lowest coefficient controls the others

Proposition A of the written proof. For large `n`, for `2 k log n ≤ D ≤ 2 k log n + 6` and for every allowed
`J` with `e < J ≤ √n log n / 20`: if the coefficient of the lowest allowed spin `e` is nonnegative, the
coefficient of spin `J` is positive.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial MeasureTheory intervalIntegral Filter Topology

theorem normGeg_zero (lam : ℝ) : normGeg lam 0 = 1 := by simp [normGeg, gegenbauer, gegenbauerOne]

theorem normGeg_one {lam : ℝ} (h : 0 < lam) : normGeg lam 1 = X := by
  have : 2 * lam ≠ 0 := by positivity
  refine Polynomial.funext fun x => ?_
  simp [normGeg, gegenbauer, gegenbauerOne]
  field_simp

/-- The comparison of `c_J` with `c_e` for `e = 0` or `e = 1`, in the variable `x`. Here `y = c_J`, and
`x₁ = 1 - 2 / n` is the point where the leading factor of the residue changes sign. -/
theorem compare_near_one {y : ℝ[X]} {K c x₁ : ℝ} {e : ℕ} (he : e ≤ 1) (hK : 6 * e ≤ K) (hK4 : 4 ≤ K)
    (hc : 9 / 10 ≤ c) (hcx : c ≤ x₁) (hx1 : x₁ ≤ 1) (hy1 : y.eval 1 = 1)
    (hpos : ∀ x ∈ Set.Icc c 1, 0 < y.eval x)
    (hder : ∀ x ∈ Set.Icc c 1, K / 2 * y.eval x ≤ (derivative y).eval x) :
    0 < y.eval x₁ / x₁ ^ e ∧ y.eval x₁ / x₁ ^ e ≤ 1 ∧ y.eval x₁ ≤ y.eval x₁ / x₁ ^ e ∧
    (∀ x ∈ Set.Icc x₁ 1, K / 8 * (y.eval x₁ / x₁ ^ e) * (x - x₁) ≤
      y.eval x - y.eval x₁ / x₁ ^ e * x ^ e) ∧
    (∀ x ∈ Set.Icc c x₁, y.eval x - y.eval x₁ / x₁ ^ e * x ^ e ≤ 0) := by
  set g : ℝ → ℝ := fun x => y.eval x / x ^ e with hg
  have hd : ∀ x ∈ Set.Icc c 1, ∃ g', HasDerivAt g g' x ∧ K / 4 * g x ≤ g' := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h1 := (y.hasDerivAt x).div (hasDerivAt_pow e x) (by positivity)
    refine ⟨_, h1, ?_⟩
    have h2 := hder x hx
    have h3 := hpos x hx
    interval_cases e
    · simp only [hg, pow_zero, div_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero, mul_one, one_pow]
      nlinarith
    · simp only [hg, pow_one, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
      rw [mul_div_assoc', div_le_div_iff₀ hx0 (by positivity)]
      push_cast at hK
      have h4 : 0 ≤ (derivative y).eval x * x - K / 4 * y.eval x * x - y.eval x := by
        have h5 : K / 2 * y.eval x * x ≤ (derivative y).eval x * x := by gcongr
        have h6 : (1 : ℝ) ≤ K / 4 * x := by nlinarith [hx.1]
        nlinarith
      nlinarith
  have hgpos : ∀ x ∈ Set.Icc c 1, 0 < g x := fun x hx =>
    div_pos (hpos x hx) (pow_pos (by linarith [hx.1]) e)
  have hmono : MonotoneOn g (Set.Icc c 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc c 1)
      (fun x hx => (hd x hx).choose_spec.1.continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    obtain ⟨g', h1, h2⟩ := hd x (interior_subset hx)
    rw [h1.deriv]
    have := hgpos x (interior_subset hx)
    exact le_trans (by positivity) h2
  have hx1m : x₁ ∈ Set.Icc c 1 := ⟨hcx, hx1⟩
  have hx10 : 0 < x₁ := by linarith
  have hmono2 : MonotoneOn (fun x => g x - K / 4 * g x₁ * x) (Set.Icc x₁ 1) := by
    have hsub : ∀ x ∈ Set.Icc x₁ 1, x ∈ Set.Icc c 1 := fun x hx => ⟨hcx.trans hx.1, hx.2⟩
    have hd2 : ∀ x ∈ Set.Icc x₁ 1, ∃ g', HasDerivAt (fun x => g x - K / 4 * g x₁ * x) g' x ∧
        0 ≤ g' := by
      intro x hx
      obtain ⟨g', h1, h2⟩ := hd x (hsub x hx)
      refine ⟨_, h1.sub ((hasDerivAt_id x).const_mul (K / 4 * g x₁)), ?_⟩
      have h3 := hmono hx1m (hsub x hx) hx.1
      nlinarith
    refine monotoneOn_of_deriv_nonneg (convex_Icc x₁ 1)
      (fun x hx => (hd2 x hx).choose_spec.1.continuousAt.continuousWithinAt)
      (fun x hx => (hd2 x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    obtain ⟨g', h1, h2⟩ := hd2 x (interior_subset hx)
    rw [h1.deriv]; exact h2
  have hg1 : g 1 = 1 := by simp [hg, hy1]
  have hrho := hgpos x₁ hx1m
  have heq : ∀ x, 0 < x → y.eval x = g x * x ^ e := fun x hx => by
    simp only [hg]; field_simp
  refine ⟨hrho, hg1 ▸ hmono hx1m (Set.right_mem_Icc.2 (by linarith)) hx1, ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · exact le_div_self (hpos x₁ hx1m).le (by positivity) (pow_le_one₀ hx10.le hx1)
  · have h1 := hmono2 (Set.left_mem_Icc.2 hx1) hx hx.1
    have hx0 : 0 < x := by linarith [hx.1]
    have h2 : 1 / 2 ≤ x ^ e := by
      interval_cases e
      · norm_num
      · rw [pow_one]; linarith [hx.1]
    change _ ≤ y.eval x - g x₁ * x ^ e
    rw [heq x hx0, ← sub_mul]
    simp only at h1
    have h3 : K / 4 * g x₁ * (x - x₁) ≤ g x - g x₁ := by linarith
    have h4 : 0 ≤ K / 4 * g x₁ * (x - x₁) := by
      have := hx.1
      exact mul_nonneg (by positivity) (by linarith)
    calc K / 8 * g x₁ * (x - x₁) = K / 4 * g x₁ * (x - x₁) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul h3 h2 (by norm_num) (h4.trans h3)
  · have hx0 : 0 < x := by linarith [hx.1]
    change y.eval x - g x₁ * x ^ e ≤ 0
    rw [heq x hx0, ← sub_mul]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (hmono ⟨hx.1, hx.2.trans hx1⟩ hx1m hx.2)) (by positivity)

theorem abs_sub_le_of_deriv_le (p : ℝ[X]) {C a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, |(derivative p).eval x| ≤ C) : |p.eval b - p.eval a| ≤ C * (b - a) := by
  have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => p.eval x)
    (f' := fun x => (derivative p).eval x) (C := C)
    (fun x _ => (p.hasDerivAt x).hasDerivWithinAt) (fun x hx => h x hx)
    (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at this
  exact this

theorem integral_inv_sq_le {b : ℝ} (hb : 2 ≤ b) : ∫ s in (2 : ℝ)..b, (s ^ 2)⁻¹ ≤ 1 / 2 := by
  have h1 : ∀ x ∈ Set.uIcc 2 b, HasDerivAt (fun s : ℝ => -s⁻¹) ((x ^ 2)⁻¹) x := fun x hx => by
    rw [Set.uIcc_of_le hb] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    exact (hasDerivAt_inv hx0).neg.congr_deriv (neg_neg _)
  have hc : IntervalIntegrable (fun s : ℝ => (s ^ 2)⁻¹) volume 2 b := by
    refine ContinuousOn.intervalIntegrable ((continuousOn_pow 2).inv₀ fun x hx => ?_)
    rw [Set.uIcc_of_le hb] at hx
    have : 0 < x := by linarith [hx.1]
    positivity
  rw [integral_eq_sub_of_hasDerivAt h1 hc]
  have : 0 < b⁻¹ := by positivity
  norm_num
  linarith

/-- For Proposition A, compare the integrands on either side of `s = 1` in `[0, 2]` and bound the tail separately. -/
theorem integral_compare_pos {f : Family} {n : ℕ} (hn : 4 ≤ n) {lam K r : ℝ} (hl : 1 / 2 ≤ lam)
    (hK : 0 < K) (hr : 0 < r) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, K / (4 * n) * r * (1 - s) ≤ φ s)
    (h2 : ∀ s ∈ Set.Icc (1 : ℝ) 2, φ s ≤ 0)
    (h3 : ∀ s ∈ Set.Icc (2 : ℝ) (n / 2), |φ s| ≤ 2 * K / n * s)
    (hmass : (n : ℝ) ^ (-(rate f + 1 / 20)) ≤ ∫ s in (0 : ℝ)..1,
      (1 - s) * (shape f n s * slowFactor f n (1 - 2 * s / n) * weight lam n s))
    (htail : ∀ s : ℝ, 2 ≤ s → s ≤ n / 2 →
      s * |shape f n s| * weight lam n s ≤ (n : ℝ) ^ (-(rate f + 1 / 4)) * (s ^ 2)⁻¹)
    (hrn : 4 * (n : ℝ) ^ (-(rate f + 1 / 4)) < r * (n : ℝ) ^ (-(rate f + 1 / 20))) :
    0 < ∫ s in (0 : ℝ)..n / 2,
      shape f n s * slowFactor f n (1 - 2 * s / n) * φ s * weight lam n s := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set G : ℝ → ℝ := fun s => shape f n s * slowFactor f n (1 - 2 * s / n) * weight lam n s with hG
  have hGc : Continuous G := ((continuous_shape f n).mul
    ((continuous_slowFactor f n).comp (by fun_prop))).mul (continuous_weight' hl n)
  have hslow : ∀ s : ℝ, 0 ≤ s → s ≤ n → 1 / 8 ≤ slowFactor f n (1 - 2 * s / n) ∧
      slowFactor f n (1 - 2 * s / n) ≤ 1 := fun s hs hs' =>
    let h := slowFactor_bounds f hn (sq_le_one_of_range (by omega) hs hs')
    ⟨h.1, h.2.1⟩
  have he : ∀ s, shape f n s * slowFactor f n (1 - 2 * s / n) * φ s * weight lam n s = G s * φ s :=
    fun s => by simp only [hG]; ring
  simp only [he]
  have hGφ : Continuous fun s => G s * φ s := hGc.mul hφ
  rw [← integral_add_adjacent_intervals (hGφ.intervalIntegrable 0 1) (hGφ.intervalIntegrable 1 (n / 2)),
    ← integral_add_adjacent_intervals (hGφ.intervalIntegrable 1 2) (hGφ.intervalIntegrable 2 (n / 2))]
  have p1 : K / (4 * n) * r * (n : ℝ) ^ (-(rate f + 1 / 20)) ≤ ∫ s in (0 : ℝ)..1, G s * φ s := by
    refine (mul_le_mul_of_nonneg_left hmass (by positivity)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (continuous_const.mul ((continuous_const.sub continuous_id).mul hGc)) _ _)
      (hGφ.intervalIntegrable _ _) fun s hs => ?_
    have hG0 : 0 ≤ G s := by
      have a1 := shape_ge f (show 3 ≤ n by omega) hs.1 hs.2
      have a2 : 0 ≤ (1 - s) * (n : ℝ) ^ (-(rate f * s)) :=
        mul_nonneg (by linarith [hs.2]) (by positivity)
      have a3 := (hslow s hs.1 (by linarith [hs.2])).1
      exact mul_nonneg (mul_nonneg (a2.trans a1) (by linarith))
        (weight_nonneg hs.1 (by linarith [hs.2]))
    calc _ = G s * (K / (4 * n) * r * (1 - s)) := by simp only [hG]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h1 s hs) hG0
  have p2 : 0 ≤ ∫ s in (1 : ℝ)..2, G s * φ s := by
    refine integral_nonneg (by norm_num) fun s hs => ?_
    have a1 := shape_nonpos f (show 3 ≤ n by omega) hs.1 hs.2
    have a3 := (hslow s (by linarith [hs.1]) (by linarith [hs.2])).1
    have hG0 : G s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg a1 (by linarith))
      (weight_nonneg (by linarith [hs.1]) (by linarith [hs.2]))
    exact mul_nonneg_of_nonpos_of_nonpos hG0 (h2 s hs)
  have p3 : -(K / n * (n : ℝ) ^ (-(rate f + 1 / 4))) ≤ ∫ s in (2 : ℝ)..n / 2, G s * φ s := by
    have hcI : IntervalIntegrable (fun s : ℝ => -(2 * K / n * ((n : ℝ) ^ (-(rate f + 1 / 4)) * (s ^ 2)⁻¹)))
        volume 2 (n / 2) := by
      refine ContinuousOn.intervalIntegrable
        ((continuousOn_const.mul (continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun x hx => ?_))).neg)
      rw [Set.uIcc_of_le (by linarith)] at hx
      have : 0 < x := by linarith [hx.1]
      positivity
    have h5 := integral_mono_on (by linarith : (2 : ℝ) ≤ n / 2) hcI
      (hGφ.intervalIntegrable _ _) fun s hs => ?_
    · refine le_trans ?_ h5
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      have h6 := integral_inv_sq_le (show (2 : ℝ) ≤ n / 2 by linarith)
      have h7 : 0 ≤ 2 * K / n * (n : ℝ) ^ (-(rate f + 1 / 4)) := by positivity
      have e1 : K / n * (n : ℝ) ^ (-(rate f + 1 / 4)) =
          2 * K / n * (n : ℝ) ^ (-(rate f + 1 / 4)) * (1 / 2) := by ring
      rw [e1, ← mul_assoc]
      exact neg_le_neg (mul_le_mul_of_nonneg_left h6 h7)
    · have hs0 : 0 ≤ s := by linarith [hs.1]
      have hsn : s ≤ n := by linarith [hs.2]
      have a1 := htail s hs.1 hs.2
      have a2 := hslow s hs0 hsn
      have a3 := weight_nonneg (lam := lam) hs0 hsn
      have a4 : |G s * φ s| ≤ 2 * K / n * ((n : ℝ) ^ (-(rate f + 1 / 4)) * (s ^ 2)⁻¹) := by
        rw [abs_mul]
        have a5 : |G s| ≤ |shape f n s| * weight lam n s := by
          simp only [hG]
          rw [abs_mul, abs_mul, abs_of_nonneg a3, abs_of_nonneg (by linarith [a2.1] :
            0 ≤ slowFactor f n (1 - 2 * s / n))]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) a2.2) a3
        calc |G s| * |φ s| ≤ (|shape f n s| * weight lam n s) * (2 * K / n * s) := by
              refine mul_le_mul a5 (h3 s hs) (abs_nonneg _) (by positivity)
          _ = 2 * K / n * (s * |shape f n s| * weight lam n s) := by ring
          _ ≤ _ := by gcongr
      exact (abs_le.1 a4).1
  have p4 : K / n * (n : ℝ) ^ (-(rate f + 1 / 4)) < K / (4 * n) * r * (n : ℝ) ^ (-(rate f + 1 / 20)) := by
    have : K / (4 * n) * r * (n : ℝ) ^ (-(rate f + 1 / 20)) =
      K / (4 * n) * (r * (n : ℝ) ^ (-(rate f + 1 / 20))) := by ring
    rw [this, show K / n * (n : ℝ) ^ (-(rate f + 1 / 4)) =
      K / (4 * n) * (4 * (n : ℝ) ^ (-(rate f + 1 / 4))) by field_simp]
    gcongr
  linarith

theorem lowestIndex_le_one (f : Family) (n : ℕ) : lowestIndex f n ≤ 1 := by
  rw [lowestIndex_eq]; omega

/-- The size of `K` in the range of Proposition A. -/
theorem slope_size {n J : ℕ} {lam k : ℝ} (hn : 10000 ≤ n) (hL : 30 ≤ Real.log n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ 2) (hl1 : k * Real.log n - 3 / 2 ≤ lam) (hl2 : lam ≤ k * Real.log n + 3 / 2)
    (hJ : 1 ≤ J) (hJ1 : (J : ℝ) ≤ √n * Real.log n / 20) :
    2 * (J : ℝ) ≤ slopeK lam J ∧ slopeK lam J ≤ n * Real.log n / 180 := by
  set L := Real.log n
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hn0 : (0 : ℝ) < n := by linarith
  have hkL : L ≤ k * L := by nlinarith
  have hkL2 : k * L ≤ 2 * L := by nlinarith
  have hl' : 0 < lam := by linarith
  set K := slopeK lam J with hKdef
  have hKmul : K * (2 * lam + 1) = 2 * (J * (J + 2 * lam)) := by
    rw [hKdef, slopeK]; field_simp
  have hKJ : 2 * (J : ℝ) ≤ K := by
    have : 2 * (J : ℝ) * (2 * lam + 1) ≤ K * (2 * lam + 1) := by rw [hKmul]; nlinarith
    exact le_of_mul_le_mul_right this (by linarith)
  refine ⟨hKJ, ?_⟩
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have hsq100 : 100 ≤ √(n : ℝ) := by
    rw [show (100 : ℝ) = √(100 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hN : (J : ℝ) * (J + 2 * lam) ≤ n * L ^ 2 / 200 := by
    have a1 : (J : ℝ) ^ 2 ≤ (√n * L / 20) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg J) hJ1 2
    have a2 : (√(n : ℝ) * L / 20) ^ 2 = n * L ^ 2 / 400 := by rw [div_pow, mul_pow, hsq]; ring
    have a3 : (J : ℝ) * (2 * lam) ≤ √n * L / 20 * (5 * L) :=
      mul_le_mul hJ1 (by linarith) (by linarith) (by positivity)
    have a4 : √(n : ℝ) * L / 20 * (5 * L) ≤ n * L ^ 2 / 400 := by
      have : 100 * √(n : ℝ) ≤ n := by nlinarith
      nlinarith [sq_nonneg L]
    nlinarith
  have a1 : 9 / 5 * L ≤ 2 * lam + 1 := by linarith
  have a2 : K * (9 / 5 * L) ≤ K * (2 * lam + 1) := by gcongr; linarith
  have a3 : K * (9 / 5 * L) ≤ n * L / 180 * (9 / 5 * L) := by
    rw [hKmul] at a2; nlinarith
  exact le_of_mul_le_mul_right a3 (by linarith)

/-- The function `c_J - r c_e` of the proof of Proposition A, with its bounds in the variable `s`. -/
theorem exists_compare {n J e : ℕ} {lam : ℝ} (hn : 10000 ≤ n) (hL : 30 ≤ Real.log n)
    (hl : 9 / 5 * Real.log n ≤ 2 * lam + 1) (he1 : e ≤ 1) (hJ2 : e + 2 ≤ J)
    (hKJ : 2 * (J : ℝ) ≤ slopeK lam J) (hKn : slopeK lam J ≤ n * Real.log n / 180) :
    ∃ (r : ℝ) (q : ℝ[X]), 0 < r ∧ (n : ℝ) ^ (-(1 / 50) : ℝ) ≤ r ∧
      (∀ x, q.eval x = (normGeg lam J).eval x - r * x ^ e) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, slopeK lam J / (4 * n) * r * (1 - s) ≤ q.eval (1 - 2 * s / n)) ∧
      (∀ s ∈ Set.Icc (1 : ℝ) 2, q.eval (1 - 2 * s / n) ≤ 0) ∧
      (∀ s ∈ Set.Icc (2 : ℝ) (n / 2), |q.eval (1 - 2 * s / n)| ≤ 2 * slopeK lam J / n * s) := by
  set L := Real.log n with hLdef
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl0 : 3 / 2 ≤ lam := by linarith
  have hl' : 0 < lam := by linarith
  have hJ2' : (e : ℝ) + 2 ≤ J := by exact_mod_cast hJ2
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have he1' : (e : ℝ) ≤ 1 := by exact_mod_cast he1
  set K := slopeK lam J with hKdef
  have hc4 : (4 : ℝ) / n ≤ 1 / 100 := by rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
  have hc0 : (0 : ℝ) < 4 / n := by positivity
  have h2n : (2 : ℝ) / n = 4 / n / 2 := by ring
  have hnear := normGeg_near_one hl0 (show 1 ≤ J by omega) (c := 1 - 4 / n) (by linarith) (by linarith)
    (fun x hx => by
      have a1 : 1 - x ^ 2 ≤ 8 / n := by
        have a2 : 1 - x ≤ 4 / n := by linarith [hx.1]
        have a3 : (8 : ℝ) / n = 2 * (4 / n) := by ring
        nlinarith [hx.2, hx.1]
      have a4 : K * (1 - x ^ 2) ≤ n * L / 180 * (8 / n) :=
        mul_le_mul hKn a1 (by nlinarith [hx.1, hx.2]) (by positivity)
      have a5 : (n : ℝ) * L / 180 * (8 / n) = 2 * L / 45 := by field_simp; ring
      rw [a5] at a4
      nlinarith [hx.1])
  obtain ⟨r1, r2, r3, r4, r5⟩ := compare_near_one (y := normGeg lam J) (K := K) (c := 1 - 4 / n)
    (x₁ := 1 - 2 / n) he1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (normGeg_eval_one hl' J) (fun x hx => (Real.exp_pos _).trans_le (hnear x hx).1)
    (fun x hx => (hnear x hx).2)
  have hrn : (n : ℝ) ^ (-(1 / 50) : ℝ) ≤
      (normGeg lam J).eval (1 - 2 / (n : ℝ)) / (1 - 2 / (n : ℝ)) ^ e := by
    refine le_trans ?_ ((hnear (1 - 2 / n) ⟨by linarith, by linarith⟩).1.trans r3)
    rw [rpow_eq_exp_log (by omega)]
    refine Real.exp_le_exp.2 ?_
    have a1 : K * (1 - (1 - 2 / (n : ℝ))) ≤ n * L / 180 * (2 / n) := by
      rw [sub_sub_cancel]; gcongr
    have a2 : (n : ℝ) * L / 180 * (2 / n) = L / 90 := by field_simp; ring
    rw [← hKdef]
    linarith
  generalize hr : (normGeg lam J).eval (1 - 2 / (n : ℝ)) / (1 - 2 / (n : ℝ)) ^ e = r at r1 r2 r3 r4 r5 hrn
  set q : ℝ[X] := normGeg lam J - C r * X ^ e with hq
  have hqe : ∀ x, q.eval x = (normGeg lam J).eval x - r * x ^ e := fun x => by simp [hq]
  have hq1 : q.eval (1 - 2 / (n : ℝ)) = 0 := by
    have : (1 - 2 / (n : ℝ)) ^ e ≠ 0 := pow_ne_zero _ (by linarith)
    rw [hqe, ← hr, div_mul_cancel₀ _ this, sub_self]
  have hqd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |(derivative q).eval x| ≤ K := by
    intro x hx
    have a1 := abs_normGeg_deriv_le hl' J (x := x) (by rw [abs_of_nonneg hx.1]; exact hx.2)
    have a2 : (derivative q).eval x = (derivative (normGeg lam J)).eval x - r * (e * x ^ (e - 1)) := by
      simp only [hq, derivative_sub, derivative_C_mul, derivative_X_pow, eval_sub, eval_mul, eval_C,
        eval_pow, eval_X]
    have a3 : |r * (e * x ^ (e - 1))| ≤ 1 := by
      rw [abs_of_nonneg (by have := hx.1; positivity)]
      have h4 : x ^ (e - 1) ≤ 1 := pow_le_one₀ hx.1 hx.2
      have h5 : 0 ≤ x ^ (e - 1) := pow_nonneg hx.1 _
      calc r * (e * x ^ (e - 1)) ≤ 1 * (1 * 1) := by gcongr
        _ = 1 := by norm_num
    rw [a2]
    refine (abs_sub _ _).trans ?_
    rw [← hKdef] at a1
    linarith
  refine ⟨r, q, r1, hrn, hqe, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have a2 : 2 * s / n ≤ 2 / n := by rw [div_le_div_iff_of_pos_right hn0]; linarith [hs.2]
    have a3 : 0 ≤ 2 * s / n := by have := hs.1; positivity
    have a1 := r4 (1 - 2 * s / n) ⟨by linarith, by linarith⟩
    rw [hqe]
    refine le_trans (le_of_eq ?_) a1
    field_simp
    ring
  · rw [hqe]
    have a2 : 2 * s / n ≤ 4 / n := by rw [div_le_div_iff_of_pos_right hn0]; linarith [hs.2]
    have a3 : 2 / n ≤ 2 * s / n := by rw [div_le_div_iff_of_pos_right hn0]; linarith [hs.1]
    exact r5 _ ⟨by linarith, by linarith⟩
  · have a1 : 2 / n ≤ 2 * s / n := by rw [div_le_div_iff_of_pos_right hn0]; linarith [hs.1]
    have a2 : 2 * s / n ≤ 1 := by rw [div_le_one hn0]; linarith [hs.2]
    have a3 := abs_sub_le_of_deriv_le q (a := 1 - 2 * s / n) (b := 1 - 2 / n) (C := K)
      (by linarith) fun x hx => hqd x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hq1, zero_sub, abs_neg] at a3
    refine a3.trans ?_
    have a4 : K * (1 - 2 / n - (1 - 2 * s / n)) = 2 * K / n * (s - 1) := by ring
    rw [a4]
    have hK0 : 0 ≤ K := by linarith
    have : 0 ≤ 2 * K / n := by positivity
    nlinarith

theorem normGeg_low {lam : ℝ} (h : 0 < lam) {e : ℕ} (he : e ≤ 1) (x : ℝ) :
    (normGeg lam e).eval x = x ^ e := by
  interval_cases e
  · simp [normGeg_zero]
  · simp [normGeg_one h]

/-- Proposition A of the written proof. -/
theorem low_spins (f : Family) : ∀ᶠ n : ℕ in atTop, ∀ D : ℝ, 2 * rate f * Real.log n ≤ D →
    D ≤ 2 * rate f * Real.log n + 6 → 0 ≤ monicResidue f n D (lowestIndex f n) →
    ∀ J, IsAllowed f n J → J ≠ lowestIndex f n → (J : ℝ) ≤ √n * Real.log n / 20 →
      0 < monicResidue f n D J := by
  have hk := rate_mem f
  filter_upwards [main_mass f, tail_pointwise f, eventually_ge_atTop 10000,
    tendsto_logN.eventually_ge_atTop 30, tendsto_logN.eventually_ge_atTop (Real.log 5 / (9 / 50))]
    with n hmass htail hn hL hL5 D hD1 hD2 h0 J hJ hJe hJ1
  have hn0 : (0 : ℝ) < n := by positivity
  have hkL : Real.log n ≤ rate f * Real.log n := by nlinarith
  have hl1 : rate f * Real.log n - 3 / 2 ≤ (D - 3) / 2 := by linarith
  have hl2 : (D - 3) / 2 ≤ rate f * Real.log n + 3 / 2 := by linarith
  obtain ⟨h1, hh1, e1⟩ := monicResidue_eq_integral f (show 4 ≤ n by omega) (show 4 ≤ D by linarith) hJ
  obtain ⟨h2, hh2, e2⟩ := monicResidue_eq_integral f (show 4 ≤ n by omega) (show 4 ≤ D by linarith)
    ((isAllowed_iff f n (lowestIndex f n)).2 (by have := lowestIndex_eq f n; omega))
  have hJ2 : lowestIndex f n + 2 ≤ J := by
    have := (isAllowed_iff f n J).1 hJ
    have := lowestIndex_eq f n
    omega
  have he1 := lowestIndex_le_one f n
  rw [e2] at h0
  have h0' := nonneg_of_mul_nonneg_right h0 hh2
  rw [e1]
  clear e1 e2 h0 hD1 hD2
  generalize (D - 3) / 2 = lam at *
  generalize lowestIndex f n = e at *
  obtain ⟨hKJ, hKn⟩ := slope_size hn hL hk.1 hk.2 hl1 hl2 (show 1 ≤ J by omega) hJ1
  obtain ⟨r, q, hr, hrn, hqe, b1, b2, b3⟩ :=
    exists_compare hn hL (by linarith) he1 hJ2 hKJ hKn
  have hK0 : 0 < slopeK lam J := by
    have : (2 : ℝ) ≤ J := by exact_mod_cast (show 2 ≤ J by omega)
    linarith
  have hrn' : 4 * (n : ℝ) ^ (-(rate f + 1 / 4)) < r * (n : ℝ) ^ (-(rate f + 1 / 20)) := by
    have a1 : (4 : ℝ) * (n : ℝ) ^ (-(rate f + 1 / 4)) <
        (n : ℝ) ^ (-(1 / 50) : ℝ) * (n : ℝ) ^ (-(rate f + 1 / 20)) := by
      rw [← Real.rpow_add hn0, rpow_eq_exp_log (by omega), rpow_eq_exp_log (by omega)]
      have a2 : (4 : ℝ) < Real.exp (Real.log 5) := by rw [Real.exp_log (by norm_num)]; norm_num
      refine (mul_lt_mul_of_pos_right a2 (Real.exp_pos _)).trans_le ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [div_le_iff₀ (by norm_num)] at hL5
      linarith
    exact a1.trans_le (mul_le_mul_of_nonneg_right hrn (by positivity))
  have hpos := integral_compare_pos (f := f) (n := n) (by omega) (lam := lam) (by linarith) hK0 hr
    (φ := fun s => q.eval (1 - 2 * s / n)) (q.continuous.comp (by fun_prop)) b1 b2 b3
    (hmass lam (by linarith) hl2) (htail lam (by linarith) hl2) hrn'
  have hcont : ∀ p : ℝ[X], Continuous fun s : ℝ => shape f n s * slowFactor f n (1 - 2 * s / n) *
      p.eval (1 - 2 * s / n) * weight lam n s := fun p =>
    (((continuous_shape f n).mul ((continuous_slowFactor f n).comp (by fun_prop))).mul
      (p.continuous.comp (by fun_prop))).mul (continuous_weight' (by linarith) n)
  have hsplit : ∫ s in (0 : ℝ)..n / 2, shape f n s * slowFactor f n (1 - 2 * s / n) *
      (normGeg lam J).eval (1 - 2 * s / n) * weight lam n s =
      (∫ s in (0 : ℝ)..n / 2, shape f n s * slowFactor f n (1 - 2 * s / n) *
        q.eval (1 - 2 * s / n) * weight lam n s) +
      r * ∫ s in (0 : ℝ)..n / 2, shape f n s * slowFactor f n (1 - 2 * s / n) *
        (normGeg lam e).eval (1 - 2 * s / n) * weight lam n s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((hcont q).intervalIntegrable _ _) (((hcont (normGeg lam e)).const_mul r).intervalIntegrable _ _)]
    refine integral_congr fun s _ => ?_
    beta_reduce
    rw [hqe, normGeg_low (by linarith) he1]
    ring
  rw [hsplit]
  exact mul_pos hh1 (add_pos_of_pos_of_nonneg hpos (mul_nonneg hr.le h0'))

end SharpCriticalDimensionsStringResidues
