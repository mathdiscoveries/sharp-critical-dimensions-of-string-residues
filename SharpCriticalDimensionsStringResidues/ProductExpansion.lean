/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.PSeries
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases

/-!
# The product `∏ (1 + z / i) e^(-z / i)`

For `|z| ≤ 1` the product over `1 ≤ i ≤ m` and its square are expanded to fourth order in `z`, with an error
`O(|z|^5)` that is uniform in `m`. The function `g(z)` of the written proof is the
limit of `z` times the `k`-th power of the product, for `k = 1` or `2`, and its Taylor coefficients contain zeta values.
Here, with the partial sums `Z₂ = ∑ 1 / i²` and `Z₃ = ∑ 1 / i³` over `1 ≤ i ≤ m`, the `k`-th power has the coefficients
`-k Z₂ / 2` at `z²` and `k Z₃ / 3` at `z³`. The coefficient at `z⁴` is bounded uniformly in `m`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Finset

/-- The partial sum `∑_{i=1}^m 1 / i^p`. -/
def powerSum (p m : ℕ) : ℝ := ∑ i ∈ Icc 1 m, 1 / (i : ℝ) ^ p

/-- The product `∏_{i=1}^m (1 + z / i) e^(-z / i)`. -/
def expProd (m : ℕ) (z : ℝ) : ℝ := ∏ i ∈ Icc 1 m, ((1 + z / i) * Real.exp (-(z / i)))

theorem powerSum_nonneg (p m : ℕ) : 0 ≤ powerSum p m := sum_nonneg fun i _ => by positivity

theorem powerSum_le_two {p : ℕ} (hp : 2 ≤ p) (m : ℕ) : powerSum p m ≤ 2 := by
  have h1 := sum_Ioo_inv_sq_le (α := ℝ) 0 (m + 1)
  have h2 : powerSum p m ≤ ∑ i ∈ Ioo 0 (m + 1), ((i : ℝ) ^ 2)⁻¹ := by
    have e : Ioo 0 (m + 1) = Icc 1 m := by ext i; simp only [mem_Ioo, mem_Icc]; omega
    rw [e]
    refine sum_le_sum fun i hi => ?_
    have h3 : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.1 hi).1
    rw [one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h3 hp)
  refine h2.trans (h1.trans ?_)
  norm_num

theorem expProd_bounds (m : ℕ) {z : ℝ} (hz : -1 ≤ z) : 0 ≤ expProd m z ∧ expProd m z ≤ 1 := by
  have h : ∀ i ∈ Icc 1 m, 0 ≤ (1 + z / i) * Real.exp (-(z / i)) ∧
      (1 + z / i) * Real.exp (-(z / i)) ≤ 1 := by
    intro i hi
    have h3 : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.1 hi).1
    have h4 : -1 ≤ z / i := by rw [le_div_iff₀ (by linarith)]; linarith
    refine ⟨mul_nonneg (by linarith) (Real.exp_pos _).le, ?_⟩
    calc (1 + z / i) * Real.exp (-(z / i)) ≤ Real.exp (z / i) * Real.exp (-(z / i)) := by
          gcongr; linarith [Real.add_one_le_exp (z / (i : ℝ))]
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact ⟨prod_nonneg fun i hi => (h i hi).1, prod_le_one₀ (fun i hi => (h i hi).1) fun i hi => (h i hi).2⟩

theorem log_expProd {m : ℕ} {z : ℝ} (hz : |z| ≤ 1 / 4) : 0 < expProd m z ∧
    |Real.log (expProd m z) - (-(powerSum 2 m / 2) * z ^ 2 + powerSum 3 m / 3 * z ^ 3
      - powerSum 4 m / 4 * z ^ 4)| ≤ 4 * |z| ^ 5 := by
  have hz0 := abs_nonneg z
  have h : ∀ i ∈ Icc 1 m, 0 < (1 + z / i) ∧ |z / i| ≤ 1 / 4 := by
    intro i hi
    have h3 : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.1 hi).1
    have h4 : |z / i| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < i by linarith)]
      exact (div_le_self hz0 h3).trans hz
    exact ⟨by linarith [(abs_le.1 h4).1], h4⟩
  have hpos : ∀ i ∈ Icc 1 m, 0 < (1 + z / i) * Real.exp (-(z / i)) := fun i hi =>
    mul_pos (h i hi).1 (Real.exp_pos _)
  refine ⟨prod_pos hpos, ?_⟩
  rw [expProd, Real.log_prod fun i hi => (hpos i hi).ne']
  have e : (∑ i ∈ Icc 1 m, Real.log ((1 + z / i) * Real.exp (-(z / i)))) -
      (-(powerSum 2 m / 2) * z ^ 2 + powerSum 3 m / 3 * z ^ 3 - powerSum 4 m / 4 * z ^ 4) =
      ∑ i ∈ Icc 1 m, (Real.log (1 + z / i) - (z / i - (z / i) ^ 2 / 2 + (z / i) ^ 3 / 3
        - (z / i) ^ 4 / 4)) := by
    have e1 : -(powerSum 2 m / 2) * z ^ 2 + powerSum 3 m / 3 * z ^ 3 - powerSum 4 m / 4 * z ^ 4 =
        ∑ i ∈ Icc 1 m, (-((z / i) ^ 2 / 2) + (z / i) ^ 3 / 3 - (z / i) ^ 4 / 4) := by
      rw [sum_sub_distrib, sum_add_distrib, powerSum, powerSum, powerSum, neg_mul, sum_neg_distrib,
        div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, sum_mul, sum_mul, sum_mul,
        sum_div, sum_div, sum_div]
      congr 1
      · congr 1
        · congr 1
          exact sum_congr rfl fun i _ => by rw [div_pow]; ring
        · exact sum_congr rfl fun i _ => by rw [div_pow]; ring
      · exact sum_congr rfl fun i _ => by rw [div_pow]; ring
    rw [e1, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [Real.log_mul (h i hi).1.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Icc 1 m, |Real.log (1 + z / i) - (z / i - (z / i) ^ 2 / 2 + (z / i) ^ 3 / 3
        - (z / i) ^ 4 / 4)| ≤ ∑ i ∈ Icc 1 m, 2 * |z| ^ 5 * (1 / (i : ℝ) ^ 5) := by
        refine sum_le_sum fun i hi => ?_
        have h4 := (h i hi).2
        have h5 := Real.abs_log_sub_add_sum_range_le (x := -(z / i)) (by rw [abs_neg]; linarith) 4
        have e2 : Real.log (1 + z / i) - (z / i - (z / i) ^ 2 / 2 + (z / i) ^ 3 / 3
            - (z / i) ^ 4 / 4) =
            (∑ j ∈ range 4, (-(z / (i : ℝ))) ^ (j + 1) / ((j : ℝ) + 1)) + Real.log (1 - -(z / i)) := by
          rw [sub_neg_eq_add]
          simp only [sum_range_succ, sum_range_zero]
          push_cast
          ring
        rw [e2]
        refine h5.trans ?_
        rw [abs_neg]
        have e3 : 2 * |z| ^ 5 * (1 / (i : ℝ) ^ 5) = 2 * |z / i| ^ 5 := by
          rw [abs_div, div_pow, Nat.abs_cast]; ring
        rw [e3, div_le_iff₀ (by linarith)]
        nlinarith [pow_nonneg (abs_nonneg (z / (i : ℝ))) 5]
    _ = 2 * |z| ^ 5 * powerSum 5 m := by rw [powerSum, mul_sum]
    _ ≤ 2 * |z| ^ 5 * 2 := by gcongr; exact powerSum_le_two (by norm_num) m
    _ = _ := by ring

/-- The exponential step of `expProd_pow_expansion`, for `z` near 0. -/
theorem exp_expansion {l a b g z : ℝ} (hz : |z| ≤ 1 / 4) (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hg : |g| ≤ 1)
    (hl : |l - (-a * z ^ 2 + b * z ^ 3 - g * z ^ 4)| ≤ 8 * |z| ^ 5) :
    |Real.exp l - (1 - a * z ^ 2 + b * z ^ 3 + (a ^ 2 / 2 - g) * z ^ 4)| ≤ 200 * |z| ^ 5 := by
  set w := |z| with hw
  have hw0 : 0 ≤ w := abs_nonneg z
  have a2 : |a * z ^ 2| ≤ 2 * w ^ 2 := by rw [abs_mul, abs_pow]; gcongr
  have a3 : |b * z ^ 3| ≤ 2 * w ^ 3 := by rw [abs_mul, abs_pow]; gcongr
  have a4 : |g * z ^ 4| ≤ 1 * w ^ 4 := by rw [abs_mul, abs_pow]; gcongr
  have p3 : w ^ 3 ≤ w ^ 2 / 4 := by nlinarith [pow_nonneg hw0 2]
  have p4 : w ^ 4 ≤ w ^ 3 / 4 := by nlinarith [pow_nonneg hw0 3]
  have p5 : w ^ 5 ≤ w ^ 4 / 4 := by nlinarith [pow_nonneg hw0 4]
  have p6 : w ^ 6 ≤ w ^ 5 / 4 := by nlinarith [pow_nonneg hw0 5]
  have w2 : 0 ≤ w ^ 2 := by positivity
  have w3 : 0 ≤ w ^ 3 := by positivity
  have b1 : |l + a * z ^ 2| ≤ 4 * w ^ 3 := by
    rw [abs_le] at hl a3 a4 ⊢
    constructor <;> nlinarith [hl.1, hl.2, a3.1, a3.2, a4.1, a4.2]
  have b2 : |l| ≤ 3 * w ^ 2 := by
    rw [abs_le] at b1 a2 ⊢
    constructor <;> nlinarith [b1.1, b1.2, a2.1, a2.2]
  have hw16 : w ^ 2 ≤ 1 / 16 := by nlinarith
  have hl1 : |l| ≤ 1 := by nlinarith
  have h1 := Real.exp_bound hl1 (n := 3) (by norm_num)
  have h2 : |Real.exp l - (1 + l + l ^ 2 / 2)| ≤ |l| ^ 3 := by
    refine le_trans (le_of_eq (congrArg abs ?_)) (h1.trans ?_)
    · simp [Finset.sum_range_succ, Nat.factorial]
    · have : 0 ≤ |l| ^ 3 := by positivity
      norm_num [Nat.factorial]
      linarith
  have h3 : |l| ^ 3 ≤ 27 * w ^ 6 := by
    calc |l| ^ 3 ≤ (3 * w ^ 2) ^ 3 := by gcongr
      _ = _ := by ring
  have h4 : |l ^ 2 / 2 - a ^ 2 / 2 * z ^ 4| ≤ 10 * w ^ 5 := by
    have e : l ^ 2 / 2 - a ^ 2 / 2 * z ^ 4 = (l + a * z ^ 2) * ((l - a * z ^ 2) / 2) := by ring
    have h5 : |(l - a * z ^ 2) / 2| ≤ 5 / 2 * w ^ 2 := by
      rw [abs_le] at b2 a2 ⊢
      constructor <;> linarith [b2.1, b2.2, a2.1, a2.2]
    rw [e, abs_mul]
    calc _ ≤ 4 * w ^ 3 * (5 / 2 * w ^ 2) := by gcongr
      _ = _ := by ring
  have w5 : 0 ≤ w ^ 5 := by positivity
  rw [abs_le] at h2 h4 hl ⊢
  constructor <;> nlinarith [h2.1, h2.2, h4.1, h4.2, hl.1, hl.2]

/-- The expansion of the product and of its square, uniformly in `m`. -/
theorem expProd_pow_expansion : ∃ K : ℝ, 0 ≤ K ∧ ∀ (m k : ℕ), 1 ≤ k → k ≤ 2 → ∃ q : ℝ, |q| ≤ K ∧
    ∀ z : ℝ, |z| ≤ 1 → |expProd m z ^ k - (1 - k * powerSum 2 m / 2 * z ^ 2
      + k * powerSum 3 m / 3 * z ^ 3 + q * z ^ 4)| ≤ K * |z| ^ 5 := by
  refine ⟨16 * 4 ^ 5, by positivity, fun m k hk1 hk2 => ?_⟩
  have h2 := powerSum_nonneg 2 m
  have h2' := powerSum_le_two (le_refl 2) m
  have h3 := powerSum_nonneg 3 m
  have h3' := powerSum_le_two (show 2 ≤ 3 by norm_num) m
  have h4 := powerSum_nonneg 4 m
  have h4' := powerSum_le_two (show 2 ≤ 4 by norm_num) m
  have hk : (1 : ℝ) ≤ k ∧ (k : ℝ) ≤ 2 := ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩
  set a : ℝ := k * powerSum 2 m / 2 with ha
  set b : ℝ := k * powerSum 3 m / 3 with hb
  set g : ℝ := k * powerSum 4 m / 4 with hg
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hg0 : 0 ≤ g := by positivity
  have ha2 : a ≤ 2 := by rw [ha]; nlinarith [hk.1, hk.2]
  have hb2 : b ≤ 2 := by rw [hb]; nlinarith [hk.1, hk.2]
  have hg1 : g ≤ 1 := by rw [hg]; nlinarith [hk.1, hk.2]
  have hq : |a ^ 2 / 2 - g| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith
  refine ⟨a ^ 2 / 2 - g, hq.trans (by norm_num), fun z hz => ?_⟩
  have hz0 := abs_nonneg z
  rcases le_or_gt |z| (1 / 4) with hz4 | hz4
  · obtain ⟨hp, hlog⟩ := log_expProd (m := m) hz4
    have e : expProd m z ^ k = Real.exp (k * Real.log (expProd m z)) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    rw [e]
    refine (exp_expansion hz4 (by rwa [abs_of_nonneg ha0]) (by rwa [abs_of_nonneg hb0])
      (by rwa [abs_of_nonneg hg0]) ?_).trans ?_
    · have e2 : k * Real.log (expProd m z) - (-a * z ^ 2 + b * z ^ 3 - g * z ^ 4) =
          k * (Real.log (expProd m z) - (-(powerSum 2 m / 2) * z ^ 2 + powerSum 3 m / 3 * z ^ 3
            - powerSum 4 m / 4 * z ^ 4)) := by rw [ha, hb, hg]; ring
      rw [e2, abs_mul, abs_of_pos (by linarith [hk.1])]
      calc (k : ℝ) * _ ≤ 2 * (4 * |z| ^ 5) := by gcongr; exact hk.2
        _ = _ := by ring
    · gcongr; norm_num
  · obtain ⟨p0, p1⟩ := expProd_bounds m (abs_le.1 hz).1
    have p2 : expProd m z ^ k ≤ 1 := pow_le_one₀ p0 p1
    have p3 : 0 ≤ expProd m z ^ k := pow_nonneg p0 k
    have hpow : ∀ (x : ℝ) (j : ℕ), |x| ≤ 2 → |x * z ^ j| ≤ 2 := fun x j hx => by
      rw [abs_mul, abs_pow]
      calc |x| * |z| ^ j ≤ 2 * 1 := by gcongr; exact pow_le_one₀ hz0 hz
        _ = 2 := by norm_num
    have c1 := abs_le.1 (hpow a 2 (by rwa [abs_of_nonneg ha0]))
    have c2 := abs_le.1 (hpow b 3 (by rwa [abs_of_nonneg hb0]))
    have c3 := abs_le.1 (hpow (a ^ 2 / 2 - g) 4 hq)
    have c4 : 1 ≤ 4 ^ 5 * |z| ^ 5 := by
      rw [← mul_pow]; exact one_le_pow₀ (by linarith)
    refine le_trans (b := (16 : ℝ)) ?_ (by linarith)
    rw [abs_le]
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]

end SharpCriticalDimensionsStringResidues
