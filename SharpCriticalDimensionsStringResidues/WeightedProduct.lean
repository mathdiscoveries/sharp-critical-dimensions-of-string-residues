/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.LogDerivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Products over the grid of zeros, and a criterion for the sign of a coefficient

The polynomials whose coefficients matter for large spins are products of `x - (1 - 2 j / n)` over
`1 ≤ j ≤ n - 1`, with multiplicities as in `IsWeight`. For `n ≥ 1`, `m ≥ 1` and `J = deg - 2 K` the coefficient of the monic harmonic `m_J` of
dimension `2 m + 3` in such a product is a positive multiple of `∫₀¹ β^J (1 - β)^(m - 1) d_K(β) dβ`, where the number
`d_K(β)` is given by a linear recursion. So the coefficient is positive if `d_K(β) > 0` for every `β` in `[0, 1]`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial Finset

/-- The zero `1 - 2 j / n`. -/
def gridZero (n j : ℕ) : ℝ := 1 - 2 * j / n

/-- The product of `(x - (1 - 2 j / n)) ^ e_j` over `1 ≤ j ≤ n - 1`. -/
def gridProd (n : ℕ) (e : ℕ → ℕ) : ℝ[X] := ∏ j ∈ Icc 1 (n - 1), (X - C (gridZero n j)) ^ e j

/-- The degree of `gridProd n e`. -/
def gridDeg (n : ℕ) (e : ℕ → ℕ) : ℕ := ∑ j ∈ Icc 1 (n - 1), e j

/-- The multiplicities that occur: all equal to `k`, which is 1 or 2, except possibly at the two ends, and
symmetric. -/
structure IsWeight (n k : ℕ) (e : ℕ → ℕ) : Prop where
  one_le : 1 ≤ k
  le_two : k ≤ 2
  bound : ∀ j ∈ Icc 1 (n - 1), 1 ≤ e j ∧ e j ≤ k
  inner : ∀ j ∈ Icc 2 (n - 2), e j = k
  symm : ∀ j ∈ Icc 1 (n - 1), e (n - j) = e j

theorem list_prod_range {M : Type*} [CommMonoid M] (F : ℝ → M) (l : List ℝ) :
    ∏ r ∈ range l.length, F (l.getD r 0) = (l.map F).prod := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.length_cons, prod_range_succ', List.map_cons, List.prod_cons, ← ih, mul_comm]; simp

theorem list_sum_range (F : ℝ → ℝ) (l : List ℝ) :
    ∑ r ∈ range l.length, F (l.getD r 0) = (l.map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]; simp

/-- A product with multiplicities can be written over an initial segment of the natural numbers. -/
theorem exists_enumeration (n : ℕ) (e : ℕ → ℕ) : ∃ z : ℕ → ℝ,
    (∀ F : ℝ → ℝ[X], ∏ r ∈ range (gridDeg n e), F (z r) =
      ∏ j ∈ Icc 1 (n - 1), F (gridZero n j) ^ e j) ∧
    (∀ F : ℝ → ℝ, ∑ r ∈ range (gridDeg n e), F (z r) = ∑ j ∈ Icc 1 (n - 1), e j * F (gridZero n j)) := by
  set m : Multiset ℝ := ∑ j ∈ Icc 1 (n - 1), Multiset.replicate (e j) (gridZero n j) with hm
  have hlen : m.toList.length = gridDeg n e := by
    rw [Multiset.length_toList, hm, Multiset.card_sum, gridDeg]; simp
  refine ⟨fun r => m.toList.getD r 0, fun F => ?_, fun F => ?_⟩
  · rw [← hlen, list_prod_range, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, hm]
    have h : ∀ s : Finset ℕ, ((∑ j ∈ s, Multiset.replicate (e j) (gridZero n j)).map F).prod =
        ∏ j ∈ s, F (gridZero n j) ^ e j := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [sum_insert ha, prod_insert ha, Multiset.map_add, Multiset.prod_add, ih]; simp
    exact h _
  · rw [← hlen, list_sum_range, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList, hm]
    have h : ∀ s : Finset ℕ, ((∑ j ∈ s, Multiset.replicate (e j) (gridZero n j)).map F).sum =
        ∑ j ∈ s, e j * F (gridZero n j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Multiset.map_add, Multiset.sum_add, ih]; simp
    exact h _

/-- The Beta integral with natural exponents. -/
theorem integral_pow_mul_one_sub_pow (a b : ℕ) : ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
    a.factorial * b.factorial / (a + b + 1).factorial := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, Nat.add_zero, Nat.factorial_succ]
    push_cast
    field_simp
    simp
  | succ b ih =>
    have h : ∀ x : ℝ, x ^ a * (1 - x) ^ (b + 1) = x ^ a * (1 - x) ^ b - x ^ (a + 1) * (1 - x) ^ b := by
      intro x; ring
    simp only [h]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), ih, ih, show a + 1 + b + 1 = (a + b + 1) + 1 by ring,
      show a + (b + 1) + 1 = (a + b + 1) + 1 by ring, Nat.factorial_succ (a + b + 1),
      Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    field_simp
    ring

/-- The coefficients of the recursion: minus the power sums of Chebyshev polynomials over the zeros, minus 1,
minus `(m - 1) β^i`. -/
def recWeight (n : ℕ) (e : ℕ → ℕ) (m : ℕ) (β : ℝ) (i : ℕ) : ℝ :=
  -(∑ j ∈ Icc 1 (n - 1), e j * chebT (gridZero n j) (2 * i)) - 1 - ((m : ℝ) - 1) * β ^ i

/-- The Chebyshev power sums of odd order vanish because the zeros are symmetric. -/
theorem cheb_sum_odd {n k : ℕ} {e : ℕ → ℕ} (he : IsWeight n k e) (hn : 1 ≤ n) {i : ℕ} (hi : ¬ Even i) :
    ∑ j ∈ Icc 1 (n - 1), (e j : ℝ) * chebT (gridZero n j) i = 0 := by
  have h1 : ∑ j ∈ Icc 1 (n - 1), (e j : ℝ) * chebT (gridZero n j) i =
      ∑ j ∈ Icc 1 (n - 1), (e (n - j) : ℝ) * chebT (gridZero n (n - j)) i := by
    refine sum_nbij' (fun j => n - j) (fun j => n - j) ?_ ?_ ?_ ?_ ?_ <;> intro j hj <;>
      rw [mem_Icc] at hj
    · rw [mem_Icc]; omega
    · rw [mem_Icc]; omega
    · omega
    · omega
    · rw [show n - (n - j) = j by omega]
  have h2 : ∀ j ∈ Icc 1 (n - 1), (e (n - j) : ℝ) * chebT (gridZero n (n - j)) i =
      -((e j : ℝ) * chebT (gridZero n j) i) := by
    intro j hj
    rw [he.symm j hj]
    rw [mem_Icc] at hj
    have h3 : gridZero n (n - j) = -gridZero n j := by
      rw [gridZero, gridZero, Nat.cast_sub (by omega)]
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp; ring
    rw [h3, chebT, chebT, Polynomial.Chebyshev.T_eval_neg]
    have : ((i : ℤ).negOnePow : ℤ) = -1 := by
      rw [Int.negOnePow_odd _ (by exact_mod_cast Nat.not_even_iff_odd.1 hi)]; rfl
    rw [this]; push_cast; ring
  rw [sum_congr rfl h2, sum_neg_distrib] at h1
  linarith

/-- The polynomial whose coefficients satisfy the recursion. -/
def genPoly (z : ℕ → ℝ) (N m : ℕ) (β : ℝ) : ℝ[X] :=
  hatProd z N * (1 - X ^ 2) * (1 - C β * X ^ 2) ^ (m - 1)

/-- A coefficient of the product is a positive multiple of a Beta average of the coefficients of `genPoly`. -/
theorem monicCoeff_eq_integral {m : ℕ} (hm : 1 ≤ m) (z : ℕ → ℝ) {N J : ℕ} (hJ : J ≤ N) :
    monicCoeff (2 * m + 3) J (linProd z N) =
      2 ^ J * ((J + m).factorial / (J.factorial * (m - 1).factorial)) *
        ∫ β in (0 : ℝ)..1, β ^ J * (1 - β) ^ (m - 1) * (genPoly z N m β).coeff (N - J) := by
  set q : ℕ → ℝ := fun i => (hatProd z N * (1 - X ^ 2) * X ^ (2 * i)).coeff (N - J) with hq
  have h1 : (hatProd z N * kernelW m J).coeff (N - J) = 2 ^ J * ∑ i ∈ range m, kerCoeff m J i * q i := by
    have e : hatProd z N * kernelW m J =
        C (2 ^ J) * ∑ i ∈ range m, C (kerCoeff m J i) * (hatProd z N * (1 - X ^ 2) * X ^ (2 * i)) := by
      rw [kernelW, kerPoly, map_sum, mul_sum, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_mul (expand ℝ 2), map_pow (expand ℝ 2), expand_X, expand_C, ← pow_mul]; ring
    rw [e, coeff_C_mul, finsetSum_coeff]
    simp only [coeff_C_mul, hq]
  have h2 : ∀ β : ℝ, (genPoly z N m β).coeff (N - J) =
      ∑ i ∈ range m, (-1) ^ i * ((m - 1).choose i : ℝ) * β ^ i * q i := by
    intro β
    have e : genPoly z N m β = ∑ i ∈ range m,
        C ((-1) ^ i * ((m - 1).choose i : ℝ) * β ^ i) * (hatProd z N * (1 - X ^ 2) * X ^ (2 * i)) := by
      rw [genPoly, show (1 - C β * X ^ 2 : ℝ[X]) = -(C β * X ^ 2) + 1 by ring, add_pow, mul_sum,
        Nat.sub_add_cancel hm]
      refine sum_congr rfl fun i _ => ?_
      rw [one_pow, mul_one, neg_pow, mul_pow, ← pow_mul]
      simp only [C_mul, C_pow, C_neg, C_1, map_natCast]
      ring
    rw [e, finsetSum_coeff]
    simp only [coeff_C_mul]
    rfl
  rw [monicCoeff_linProd hm, ite_eq_left hJ, h1]
  have h3 : ∫ β in (0 : ℝ)..1, β ^ J * (1 - β) ^ (m - 1) * (genPoly z N m β).coeff (N - J) =
      ∑ i ∈ range m, (-1) ^ i * ((m - 1).choose i : ℝ) * q i *
        ((J + i).factorial * (m - 1).factorial / (J + m + i).factorial) := by
    simp only [h2, mul_sum]
    rw [intervalIntegral.integral_finsetSum fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    refine sum_congr rfl fun i _ => ?_
    have e : ∀ β : ℝ, β ^ J * (1 - β) ^ (m - 1) * ((-1) ^ i * ((m - 1).choose i : ℝ) * β ^ i * q i) =
        (-1) ^ i * ((m - 1).choose i : ℝ) * q i * (β ^ (J + i) * (1 - β) ^ (m - 1)) := by
      intro β; ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow,
      show J + i + (m - 1) + 1 = J + m + i by omega]
  rw [h3, mul_assoc, mul_sum, mul_sum]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [kerCoeff, betaRatio]
  field_simp

theorem gridProd_eq_linProd {n : ℕ} {e : ℕ → ℕ} {z : ℕ → ℝ}
    (hz : ∀ F : ℝ → ℝ[X], ∏ r ∈ range (gridDeg n e), F (z r) =
      ∏ j ∈ Icc 1 (n - 1), F (gridZero n j) ^ e j) : gridProd n e = linProd z (gridDeg n e) := by
  rw [gridProd, linProd, hz fun x => X - C x]

theorem hatProd_coeff_zero (z : ℕ → ℝ) (N : ℕ) : (hatProd z N).coeff 0 = (1 / 2) ^ N := by
  rw [coeff_zero_eq_eval_zero, hatProd, eval_prod]
  simp

/-- The logarithmic derivative of `genPoly`. -/
theorem genPoly_logDer {n k m : ℕ} {e : ℕ → ℕ} (hm : 1 ≤ m) {z : ℕ → ℝ}
    (hz : ∀ F : ℝ → ℝ, ∑ r ∈ range (gridDeg n e), F (z r) = ∑ j ∈ Icc 1 (n - 1), e j * F (gridZero n j))
    (he : IsWeight n k e) (hn : 1 ≤ n) (β : ℝ) : ∃ E : PowerSeries ℝ,
    IsLogDer (genPoly z (gridDeg n e) m β : PowerSeries ℝ) E ∧ PowerSeries.coeff 0 E = 0 ∧
    (∀ i, ¬ Even i → PowerSeries.coeff i E = 0) ∧
    ∀ i, 1 ≤ i → PowerSeries.coeff (2 * i) E / 2 = recWeight n e m β i := by
  have h1 := IsLogDer.prod (fun r => isLogDer_factor (z r)) (gridDeg n e)
  have h2 := (h1.mul (isLogDer_quad 1)).mul ((isLogDer_quad β).pow (m - 1))
  have hG : (genPoly z (gridDeg n e) m β : PowerSeries ℝ) =
      (∏ r ∈ range (gridDeg n e), ((C (1 / 2) * (1 + X ^ 2) - C (z r) * X : ℝ[X]) : PowerSeries ℝ)) *
        ((1 - C 1 * X ^ 2 : ℝ[X]) : PowerSeries ℝ) * ((1 - C β * X ^ 2 : ℝ[X]) : PowerSeries ℝ) ^ (m - 1) := by
    rw [genPoly, hatProd, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow,
      ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod, C_1, one_mul]
    rfl
  rw [← hG, ← map_natCast (PowerSeries.C (R := ℝ))] at h2
  refine ⟨_, h2, ?_, ?_, ?_⟩
  · rw [map_add, map_add, map_sum, PowerSeries.coeff_C_mul]
    simp
  · intro i hi
    rw [map_add, map_add, map_sum, PowerSeries.coeff_C_mul]
    simp only [PowerSeries.coeff_mk, hi, and_false, ite_false, mul_zero, add_zero]
    have hi0 : i ≠ 0 := by rintro rfl; exact hi (by simp)
    simp only [hi0, ite_false]
    rw [← mul_sum, hz fun x => chebT x i, cheb_sum_odd he hn hi, mul_zero]
  · intro i hi
    have hi0 : 2 * i ≠ 0 := by omega
    have hi1 : Even (2 * i) := by simp
    rw [map_add, map_add, map_sum, PowerSeries.coeff_C_mul]
    simp only [PowerSeries.coeff_mk, hi0, hi1, ne_eq, not_false_eq_true, and_self, ite_true, ite_false]
    rw [← mul_sum, hz fun x => chebT x (2 * i), Nat.mul_div_cancel_left i (by norm_num : 0 < 2), recWeight,
      Nat.cast_sub hm]
    push_cast
    ring

/-- Positivity of the solution of the recursion for every `β` gives positivity of the coefficient. -/
theorem monicCoeff_gridProd_pos {n k m J K : ℕ} {e : ℕ → ℕ} (he : IsWeight n k e) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hK : gridDeg n e = J + 2 * K)
    (h : ∀ β : ℝ, 0 ≤ β → β ≤ 1 → ∀ d : ℕ → ℝ, d 0 = 1 →
      (∀ l : ℕ, (l : ℝ) * d l = ∑ i ∈ Icc 1 l, recWeight n e m β i * d (l - i)) → 0 < d K) :
    0 < monicCoeff (2 * m + 3) J (gridProd n e) := by
  obtain ⟨z, hz1, hz2⟩ := exists_enumeration n e
  rw [gridProd_eq_linProd hz1, monicCoeff_eq_integral hm z (by omega)]
  refine mul_pos (by positivity) ?_
  have hpos : ∀ β : ℝ, 0 ≤ β → β ≤ 1 → 0 < (genPoly z (gridDeg n e) m β).coeff (gridDeg n e - J) := by
    intro β h0 h1
    obtain ⟨E, hE, hE0, hEo, hEe⟩ := genPoly_logDer hm hz2 he hn β
    have hrec := (hE.even_rec hE0 hEo).2
    set c : ℝ := (1 / 2) ^ gridDeg n e with hc
    have hc0 : 0 < c := by positivity
    have hG0 : (genPoly z (gridDeg n e) m β).coeff 0 = c := by
      rw [genPoly, mul_coeff_zero, mul_coeff_zero, hatProd_coeff_zero, coeff_zero_eq_eval_zero (p := (_ : ℝ[X]) ^ _),
        eval_pow]
      simp [hc]
    have := h β h0 h1 (fun l => (genPoly z (gridDeg n e) m β).coeff (2 * l) / c) (by simp [hG0, hc0.ne'])
      (fun l => by
        have h2 := hrec l
        rw [Polynomial.coeff_coe] at h2
        rw [mul_div_assoc', h2, sum_div]
        refine sum_congr rfl fun i hi => ?_
        rw [hEe i (mem_Icc.1 hi).1, Polynomial.coeff_coe, mul_div_assoc])
    rw [show gridDeg n e - J = 2 * K by omega]
    exact (div_pos_iff_of_pos_right hc0).1 this
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun β hβ => ?_) one_pos
  · refine Continuous.intervalIntegrable ?_ _ _
    have : Continuous fun β : ℝ => (genPoly z (gridDeg n e) m β).coeff (gridDeg n e - J) := by
      have h2 : ∀ β : ℝ, genPoly z (gridDeg n e) m β = hatProd z (gridDeg n e) * (1 - X ^ 2) *
          ∑ i ∈ range (m - 1 + 1), C ((-1) ^ i * ((m - 1).choose i : ℝ) * β ^ i) * X ^ (2 * i) := by
        intro β
        rw [genPoly, show (1 - C β * X ^ 2 : ℝ[X]) = -(C β * X ^ 2) + 1 by ring, add_pow]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [one_pow, mul_one, neg_pow, mul_pow, ← pow_mul]
        simp only [C_mul, C_pow, C_neg, C_1, map_natCast]
        ring
      simp only [h2, mul_sum, finsetSum_coeff]
      refine continuous_finsetSum _ fun i _ => ?_
      have h3 : ∀ β : ℝ, (hatProd z (gridDeg n e) * (1 - X ^ 2) *
          (C ((-1) ^ i * ((m - 1).choose i : ℝ) * β ^ i) * X ^ (2 * i))).coeff (gridDeg n e - J) =
          (-1) ^ i * ((m - 1).choose i : ℝ) * β ^ i *
            (hatProd z (gridDeg n e) * (1 - X ^ 2) * X ^ (2 * i)).coeff (gridDeg n e - J) := by
        intro β
        rw [← coeff_C_mul]; congr 1; ring_nf
      simp only [h3]
      fun_prop
    fun_prop
  · have h1 : 0 < 1 - β := by linarith [hβ.2]
    have h2 : 0 < β := hβ.1
    have := hpos β hβ.1.le hβ.2.le
    positivity

end SharpCriticalDimensionsStringResidues
