/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# Moments of a Gamma density near its mean

Section 3 of the written proof uses the moments of `z = 1 - X`, where `X` has the density proportional to
`s^(a-1) e^(-M s)` on `s > 0`, with `a = M + c > 0` and `M > 0`. This file has the exact moments of `X`. It also has the
expansion of the integral of `z + b₃ z³ + b₄ z⁴ + b₅ z⁵` against this weight, relative to the mass, for `M ≥ 1` and
bounded `c, b₃, b₄, b₅`: it is `-c / M + (3 b₄ - (2 + 3 c) b₃) / M²` up to an error of order `1 / M³`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open MeasureTheory Set

/-- The weight `s^(a-1) e^(-M s)`. -/
def gammaWeight (a M s : ℝ) : ℝ := s ^ (a - 1) * Real.exp (-(M * s))

/-- Its integral over `s > 0`, for `a > 0` and `M > 0`. -/
def gammaMass (a M : ℝ) : ℝ := (1 / M) ^ a * Real.Gamma a

theorem gammaMass_pos {a M : ℝ} (ha : 0 < a) (hM : 0 < M) : 0 < gammaMass a M :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos ha)

theorem pow_mul_gammaWeight (a M : ℝ) (j : ℕ) {s : ℝ} (hs : s ∈ Ioi (0 : ℝ)) :
    s ^ j * gammaWeight a M s = s ^ (a + j - 1) * Real.exp (-(M * s)) := by
  have hs0 : 0 < s := hs
  rw [gammaWeight, ← mul_assoc, ← Real.rpow_natCast s j, ← Real.rpow_add hs0]
  congr 2; ring

theorem gamma_add_nat {a : ℝ} (ha : 0 < a) (j : ℕ) :
    Real.Gamma (a + j) = (∏ i ∈ Finset.range j, (a + i)) * Real.Gamma a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih, Finset.prod_range_succ]
    ring

theorem integrableOn_pow_gammaWeight {a M : ℝ} (ha : 0 < a) (hM : 0 < M) (j : ℕ) :
    IntegrableOn (fun s => s ^ j * gammaWeight a M s) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a + j - 1) (b := M)
    (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) one_pos hM
  refine h.congr_fun (fun s hs => ?_) measurableSet_Ioi
  beta_reduce
  rw [pow_mul_gammaWeight a M j hs, Real.rpow_one, neg_mul]

theorem integral_pow_gammaWeight {a M : ℝ} (ha : 0 < a) (hM : 0 < M) (j : ℕ) :
    ∫ s in Ioi (0 : ℝ), s ^ j * gammaWeight a M s =
      gammaMass a M * ((∏ i ∈ Finset.range j, (a + i)) / M ^ j) := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun s hs => pow_mul_gammaWeight a M j hs,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hM, gamma_add_nat ha, gammaMass,
    Real.rpow_add (by positivity), Real.rpow_natCast, one_div, inv_pow]
  field_simp

theorem integral_sum_gammaWeight {a M : ℝ} (ha : 0 < a) (hM : 0 < M) (c : ℕ → ℝ) (N : ℕ) :
    IntegrableOn (fun s => (∑ j ∈ Finset.range N, c j * s ^ j) * gammaWeight a M s) (Ioi 0) ∧
    ∫ s in Ioi (0 : ℝ), (∑ j ∈ Finset.range N, c j * s ^ j) * gammaWeight a M s =
      gammaMass a M * ∑ j ∈ Finset.range N, c j * ((∏ i ∈ Finset.range j, (a + i)) / M ^ j) := by
  have e : (fun s => (∑ j ∈ Finset.range N, c j * s ^ j) * gammaWeight a M s) =
      fun s => ∑ j ∈ Finset.range N, c j * (s ^ j * gammaWeight a M s) := by
    funext s; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  have hi : ∀ j ∈ Finset.range N, Integrable (fun s => c j * (s ^ j * gammaWeight a M s))
      (volume.restrict (Ioi 0)) := fun j _ =>
    (integrableOn_pow_gammaWeight ha hM j).const_mul (c j)
  rw [e]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_pow_gammaWeight ha hM]
  ring

/-- The bounds of a remainder `t³ (A + B t + C t² + D t³)`. -/
theorem abs_poly_remainder {t A B C D K : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hA : |A| ≤ K) (hB : |B| ≤ K)
    (hC : |C| ≤ K) (hD : |D| ≤ K) : |t ^ 3 * (A + B * t + C * t ^ 2 + D * t ^ 3)| ≤ 4 * K * t ^ 3 := by
  have hK : 0 ≤ K := (abs_nonneg A).trans hA
  have h3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
  have hle : ∀ (X : ℝ) (m : ℕ), |X| ≤ K → |X * t ^ m| ≤ K := fun X m hX => by
    rw [abs_mul, abs_pow, abs_of_nonneg ht0]
    calc |X| * t ^ m ≤ K * 1 := mul_le_mul hX (pow_le_one₀ ht0 ht1) (pow_nonneg ht0 m) hK
      _ = K := mul_one K
  have h1 : |A + B * t + C * t ^ 2 + D * t ^ 3| ≤ 4 * K := by
    have hB' := hle B 1 hB
    rw [pow_one] at hB'
    refine (abs_add_le _ _).trans ?_
    have h4 := (abs_add_le (A + B * t) (C * t ^ 2))
    have h5 := (abs_add_le A (B * t))
    linarith [hle C 2 hC, hle D 3 hD]
  rw [abs_mul, abs_of_nonneg h3]
  nlinarith

/-- The moments of the polynomial that appears in the expansion of the lowest coefficient. -/
theorem moment_expansion {B : ℝ} (hB : 1 ≤ B) : ∃ K : ℝ, 0 ≤ K ∧ ∀ M c b₃ b₄ b₅ : ℝ, 1 ≤ M →
    0 < M + c → |c| ≤ B → |b₃| ≤ B → |b₄| ≤ B → |b₅| ≤ B →
    IntegrableOn (fun s => ((1 - s) + b₃ * (1 - s) ^ 3 + b₄ * (1 - s) ^ 4 + b₅ * (1 - s) ^ 5) *
      gammaWeight (M + c) M s) (Ioi 0) ∧
    |(∫ s in Ioi (0 : ℝ), ((1 - s) + b₃ * (1 - s) ^ 3 + b₄ * (1 - s) ^ 4 + b₅ * (1 - s) ^ 5) *
      gammaWeight (M + c) M s) -
      gammaMass (M + c) M * (-c / M + (3 * b₄ - (2 + 3 * c) * b₃) / M ^ 2)| ≤
        gammaMass (M + c) M * (K / M ^ 3) ∧
    IntegrableOn (fun s => (1 - s) ^ 6 * gammaWeight (M + c) M s) (Ioi 0) ∧
    ∫ s in Ioi (0 : ℝ), (1 - s) ^ 6 * gammaWeight (M + c) M s ≤ gammaMass (M + c) M * (K / M ^ 3) := by
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have hB3 : B ^ 2 ≤ B ^ 3 := by nlinarith [sq_nonneg B]
  have hB4 : B ^ 3 ≤ B ^ 4 := by nlinarith [pow_nonneg (by linarith : 0 ≤ B) 3]
  have hB5 : B ^ 4 ≤ B ^ 5 := by nlinarith [pow_nonneg (by linarith : 0 ≤ B) 4]
  have hB6 : B ^ 5 ≤ B ^ 6 := by nlinarith [pow_nonneg (by linarith : 0 ≤ B) 5]
  have hB1 : 1 ≤ B ^ 6 := one_le_pow₀ hB
  refine ⟨4 * (3000 * B ^ 6), by positivity, fun M c b₃ b₄ b₅ hM ha hc h3 h4 h5 => ?_⟩
  have hM0 : 0 < M := by linarith
  set t := M⁻¹ with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ hM
  have hZ := gammaMass_pos ha hM0
  have hr : ∀ j : ℕ, (∏ i ∈ Finset.range j, (M + c + i)) / M ^ j =
      ∏ i ∈ Finset.range j, (1 + c * t + i * t) := fun j => by
    have h1 : ∀ i ∈ Finset.range j, 1 + c * t + i * t = (M + c + i) / M := fun i _ => by
      rw [ht]; field_simp
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  have hp : ∀ m : ℕ, |c| ^ m ≤ B ^ m := fun m => pow_le_pow_left₀ (abs_nonneg c) hc m
  have hcp : ∀ m : ℕ, |c ^ m| ≤ B ^ m := fun m => by rw [abs_pow]; exact hp m
  have q2 := abs_le.1 (hcp 2)
  have q3 := abs_le.1 (hcp 3)
  have q4 := abs_le.1 (hcp 4)
  have q5 := abs_le.1 (hcp 5)
  have q6 := abs_le.1 (hcp 6)
  have q1 := abs_le.1 hc
  have hmulB : ∀ b X Y : ℝ, |b| ≤ B → |X| ≤ Y → |b * X| ≤ B * Y := fun b X Y hb hX => by
    rw [abs_mul]; exact mul_le_mul hb hX (abs_nonneg _) (by linarith)
  obtain ⟨i1, e1⟩ := integral_sum_gammaWeight ha hM0 (fun j => match j with
    | 0 => 1 + b₃ + b₄ + b₅ | 1 => -1 - 3 * b₃ - 4 * b₄ - 5 * b₅ | 2 => 3 * b₃ + 6 * b₄ + 10 * b₅
    | 3 => -b₃ - 4 * b₄ - 10 * b₅ | 4 => b₄ + 5 * b₅ | 5 => -b₅ | _ => 0) 6
  obtain ⟨i2, e2⟩ := integral_sum_gammaWeight ha hM0 (fun j => match j with
    | 0 => 1 | 1 => -6 | 2 => 15 | 3 => -20 | 4 => 15 | 5 => -6 | 6 => 1 | _ => 0) 7
  have f1 : (fun s => ((1 - s) + b₃ * (1 - s) ^ 3 + b₄ * (1 - s) ^ 4 + b₅ * (1 - s) ^ 5) *
      gammaWeight (M + c) M s) = _ := funext fun s => by
    rw [show ((1 - s) + b₃ * (1 - s) ^ 3 + b₄ * (1 - s) ^ 4 + b₅ * (1 - s) ^ 5) = _ from
      show _ = ∑ j ∈ Finset.range 6, (fun j => match j with
        | 0 => 1 + b₃ + b₄ + b₅ | 1 => -1 - 3 * b₃ - 4 * b₄ - 5 * b₅ | 2 => 3 * b₃ + 6 * b₄ + 10 * b₅
        | 3 => -b₃ - 4 * b₄ - 10 * b₅ | 4 => b₄ + 5 * b₅ | 5 => -b₅ | _ => 0 : ℕ → ℝ) j * s ^ j by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring]
  have f2 : (fun s => (1 - s) ^ 6 * gammaWeight (M + c) M s) = _ := funext fun s => by
    rw [show (1 - s) ^ 6 = _ from
      show _ = ∑ j ∈ Finset.range 7, (fun j => match j with
        | 0 => 1 | 1 => -6 | 2 => 15 | 3 => -20 | 4 => 15 | 5 => -6 | 6 => 1 | _ => 0 : ℕ → ℝ) j * s ^ j by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring]
  rw [f1, f2, e1, e2]
  refine ⟨i1, ?_, i2, ?_⟩
  · simp only [hr]
    rw [← mul_sub, abs_mul, abs_of_pos hZ]
    refine mul_le_mul_of_nonneg_left ?_ hZ.le
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, ← ht]
    refine le_trans (le_of_eq (congrArg abs ?_)) (abs_poly_remainder ht0 ht1
      (A := b₃ * (-c ^ 3 - 3 * c ^ 2 - 2 * c) + b₄ * (6 * c ^ 2 + 14 * c + 6) + b₅ * (-15 * c - 20))
      (B := b₄ * (c ^ 4 + 6 * c ^ 3 + 11 * c ^ 2 + 6 * c)
        + b₅ * (-10 * c ^ 3 - 50 * c ^ 2 - 70 * c - 24))
      (C := b₅ * (-c ^ 5 - 10 * c ^ 4 - 35 * c ^ 3 - 50 * c ^ 2 - 24 * c)) (D := 0)
      (K := 3000 * B ^ 6) ?_ ?_ ?_ ?_)
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
        Finset.prod_range_zero]
      push_cast
      ring
    · have a1 := hmulB b₃ (-c ^ 3 - 3 * c ^ 2 - 2 * c) (6 * B ^ 3) h3
        (abs_le.2 ⟨by linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2], by linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2]⟩)
      have a2 := hmulB b₄ (6 * c ^ 2 + 14 * c + 6) (26 * B ^ 3) h4
        (abs_le.2 ⟨by linarith [q1.1, q1.2, q2.1, q2.2], by linarith [q1.1, q1.2, q2.1, q2.2]⟩)
      have a3 := hmulB b₅ (-15 * c - 20) (35 * B ^ 3) h5
        (abs_le.2 ⟨by linarith [q1.1, q1.2], by linarith [q1.1, q1.2]⟩)
      refine (abs_add_le _ _).trans ((add_le_add_left ((abs_add_le _ _).trans (add_le_add a1 a2)) _).trans ?_)
      nlinarith
    · have a2 := hmulB b₄ (c ^ 4 + 6 * c ^ 3 + 11 * c ^ 2 + 6 * c) (24 * B ^ 4) h4
        (abs_le.2 ⟨by linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2], by linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]⟩)
      have a3 := hmulB b₅ (-10 * c ^ 3 - 50 * c ^ 2 - 70 * c - 24) (154 * B ^ 4) h5
        (abs_le.2 ⟨by linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2], by linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2]⟩)
      refine (abs_add_le _ _).trans ((add_le_add a2 a3).trans ?_)
      nlinarith
    · have a3 := hmulB b₅ (-c ^ 5 - 10 * c ^ 4 - 35 * c ^ 3 - 50 * c ^ 2 - 24 * c) (120 * B ^ 5) h5
        (abs_le.2 ⟨by linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2],
          by linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2]⟩)
      refine a3.trans ?_
      nlinarith
    · rw [abs_zero]; positivity
  · simp only [hr]
    refine mul_le_mul_of_nonneg_left ?_ hZ.le
    rw [div_eq_mul_inv, ← inv_pow, ← ht]
    refine (le_abs_self _).trans (le_trans (le_of_eq (congrArg abs ?_)) (abs_poly_remainder ht0 ht1
      (A := 15) (B := 45 * c ^ 2 + 165 * c + 130)
      (C := 15 * c ^ 4 + 130 * c ^ 3 + 375 * c ^ 2 + 404 * c + 120)
      (D := c ^ 6 + 15 * c ^ 5 + 85 * c ^ 4 + 225 * c ^ 3 + 274 * c ^ 2 + 120 * c)
      (K := 3000 * B ^ 6) ?_ ?_ ?_ ?_))
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
        Finset.prod_range_zero]
      push_cast
      ring
    · rw [abs_of_pos (by norm_num)]; linarith
    · exact abs_le.2 ⟨by linarith [q1.1, q1.2, q2.1, q2.2], by linarith [q1.1, q1.2, q2.1, q2.2]⟩
    · exact abs_le.2 ⟨by linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2],
        by linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]⟩
    · exact abs_le.2 ⟨by linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2],
        by linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2]⟩

/-- A lower bound for the mass. -/
theorem gammaMass_ge {a M : ℝ} (ha : 1 ≤ a) (hM : 0 < M) :
    Real.exp (-(M + 1)) / M ≤ gammaMass a M := by
  have h0 := integral_pow_gammaWeight (show 0 < a by linarith) hM 0
  have hi := integrableOn_pow_gammaWeight (show 0 < a by linarith) hM 0
  simp only [pow_zero, one_mul, Finset.range_zero, Finset.prod_empty, div_one, mul_one] at h0 hi
  rw [← h0]
  have hsub : Ioc (1 : ℝ) (1 + 1 / M) ⊆ Ioi 0 := fun s hs => lt_trans one_pos hs.1
  have h1 : ∫ _s in Ioc (1 : ℝ) (1 + 1 / M), Real.exp (-(M + 1)) ≤
      ∫ s in Ioc (1 : ℝ) (1 + 1 / M), gammaWeight a M s := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hsub) measurableSet_Ioc
      fun s hs => ?_
    have h2 : 1 ≤ s ^ (a - 1) := Real.one_le_rpow hs.1.le (by linarith)
    have h3 : Real.exp (-(M + 1)) ≤ Real.exp (-(M * s)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      calc M * s ≤ M * (1 + 1 / M) := by have := hs.2; gcongr
        _ = M + 1 := by field_simp
    rw [gammaWeight]
    nlinarith [Real.exp_pos (-(M * s))]
  rw [setIntegral_const, Measure.real, Real.volume_Ioc, add_sub_cancel_left,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, one_div_mul_eq_div] at h1
  refine h1.trans (setIntegral_mono_set hi ?_ hsub.eventuallyLE)
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
  have hs0 : 0 < s := hs
  exact mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.exp_pos _).le

end SharpCriticalDimensionsStringResidues
