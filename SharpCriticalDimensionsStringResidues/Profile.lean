/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.Residues
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# The residues in the variable `s = n (1 - x) / 2`

With `x = 1 - 2 s / n` one has `P_n = (n-1)! p(s)`, where `p(s) = ∏_{j=1}^{n-1} (1 - s / j)`, and `A_n` is a
positive multiple of `q(s) = ∏_{j=2}^{n-2} (1 - s / j)`. This file has the bounds for `p` and `q` that replace
the Gamma-function estimates (2.4), (2.5) and those in the proof of Lemma 2.1 of the written proof. No
Gamma function appears.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial

/-- `p(s) = ∏_{j=1}^{n-1} (1 - s / j)`. -/
def prodP (n : ℕ) (s : ℝ) : ℝ := ∏ j ∈ Finset.Icc 1 (n - 1), (1 - s / j)

/-- `q(s) = ∏_{j=2}^{n-2} (1 - s / j)`. -/
def prodQ (n : ℕ) (s : ℝ) : ℝ := ∏ j ∈ Finset.Icc 2 (n - 2), (1 - s / j)

theorem prodP_eq (n : ℕ) (hn : 3 ≤ n) (s : ℝ) :
    prodP n s = (1 - s) * (1 - s / ((n : ℝ) - 1)) * prodQ n s := by
  have h1 : Finset.Icc 1 (n - 1) = insert 1 (insert (n - 1) (Finset.Icc 2 (n - 2))) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [prodP, h1, Finset.prod_insert (by simp only [Finset.mem_Icc, Finset.mem_insert]; omega),
    Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), prodQ, Nat.cast_one, div_one,
    Nat.cast_sub (by omega), Nat.cast_one, mul_assoc]

theorem prod_linear_eq {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ) (hS : ∀ j ∈ S, 1 ≤ j) (s : ℝ) :
    (∏ j ∈ S, (tVar n + C (j : ℝ))).eval (1 - 2 * s / n) =
      (∏ j ∈ S, (j : ℝ)) * ∏ j ∈ S, (1 - s / j) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [eval_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' : (j : ℝ) ≠ 0 := by have := hS j hj; positivity
  rw [eval_add, tVar_eval, eval_C]
  field_simp
  ring

theorem polyP_eval_profile {n : ℕ} (hn : 1 ≤ n) : ∃ c : ℝ, 0 < c ∧
    ∀ s : ℝ, (polyP n).eval (1 - 2 * s / n) = c * prodP n s :=
  ⟨∏ j ∈ Finset.Icc 1 (n - 1), (j : ℝ), Finset.prod_pos fun j hj => by
    have := (Finset.mem_Icc.1 hj).1; positivity,
    fun s => prod_linear_eq hn _ (fun j hj => (Finset.mem_Icc.1 hj).1) s⟩

theorem polyA_eval_profile {n : ℕ} (hn : 1 ≤ n) : ∃ c : ℝ, 0 < c ∧
    ∀ s : ℝ, (polyA n).eval (1 - 2 * s / n) = c * prodQ n s :=
  ⟨∏ j ∈ Finset.Icc 2 (n - 2), (j : ℝ), Finset.prod_pos fun j hj => by
    have := (Finset.mem_Icc.1 hj).1; positivity,
    fun s => prod_linear_eq hn _ (fun j hj => by have := (Finset.mem_Icc.1 hj).1; omega) s⟩

/-! ## Lower bounds on `[0, 1]` and signs on `[0, 2]` -/

theorem prodQ_nonneg (n : ℕ) {s : ℝ} (hs : s ≤ 2) : 0 ≤ prodQ n s :=
  Finset.prod_nonneg fun j hj => by
    have h2 : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith

theorem rpow_neg_le_prod {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ∀ m : ℕ, ((m : ℝ) + 1) ^ (-s) ≤
    ∏ j ∈ Finset.Icc 2 (m + 1), (1 - s / (j : ℝ)) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hr : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    -- Bernoulli's inequality for the last factor
    have h2 : ((m : ℝ) + 1) ^ s * ((m : ℝ) + 2) ^ (-s) ≤ 1 - s / ((m + 1 + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_neg hr.le, ← div_eq_mul_inv, ← Real.div_rpow hm.le hr.le]
      have e : ((m : ℝ) + 1) / ((m : ℝ) + 2) = 1 + -(1 / ((m : ℝ) + 2)) := by field_simp; ring
      have h3 : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 := by
        rw [div_le_one hr]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      rw [e]
      refine (rpow_one_add_le_one_add_mul_self (by linarith) h0 h1).trans (le_of_eq ?_)
      push_cast
      field_simp
      ring
    have h4 : 0 ≤ ((m : ℝ) + 1) ^ s * ((m : ℝ) + 2) ^ (-s) := by positivity
    calc (((m + 1 : ℕ) : ℝ) + 1) ^ (-s)
        = ((m : ℝ) + 1) ^ (-s) * (((m : ℝ) + 1) ^ s * ((m : ℝ) + 2) ^ (-s)) := by
          rw [← mul_assoc, ← Real.rpow_add hm, neg_add_cancel, Real.rpow_zero, one_mul]
          push_cast; ring_nf
      _ ≤ _ := mul_le_mul ih h2 h4 (le_trans (by positivity) ih)

theorem prodQ_ge {n : ℕ} (hn : 3 ≤ n) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (n : ℝ) ^ (-s) ≤ prodQ n s := by
  have h := rpow_neg_le_prod h0 h1 (n - 3)
  rw [show n - 3 + 1 = n - 2 by omega] at h
  refine le_trans ?_ h
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_sub hn]
  exact Real.rpow_le_rpow_of_nonpos (by push_cast; linarith) (by push_cast; linarith) (by linarith)

theorem prodP_ge {n : ℕ} (hn : 3 ≤ n) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (1 - s) * (n : ℝ) ^ (-s) ≤ prodP n s := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h := rpow_neg_le_prod h0 h1 (n - 2)
  rw [show n - 2 + 1 = n - 1 by omega] at h
  have e : prodP n s = (1 - s) * ∏ j ∈ Finset.Icc 2 (n - 1), (1 - s / (j : ℝ)) := by
    have h1 : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [prodP, h1, Finset.prod_insert (by simp), Nat.cast_one, div_one]
  rw [e]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h) (by linarith)
  rw [Nat.cast_sub (by omega)]
  exact Real.rpow_le_rpow_of_nonpos (by push_cast; linarith) (by push_cast; linarith) (by linarith)

theorem prodP_nonpos {n : ℕ} (hn : 3 ≤ n) {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) : prodP n s ≤ 0 := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [prodP_eq n hn, mul_assoc]
  refine mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg ?_ (prodQ_nonneg n h2))
  rw [sub_nonneg, div_le_one (by linarith)]
  linarith

/-! ## Upper bounds -/

theorem log_le_harmonicSum {n : ℕ} (hn : 1 ≤ n) :
    Real.log n ≤ ∑ j ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / j := by
  have h := log_add_one_le_harmonic (n - 1)
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel] at h
  simpa [one_div] using h

/-- The estimate in the proof of Lemma 2.1 for `s` in a bounded interval. -/
theorem abs_prodP_le {n : ℕ} (hn : 22 ≤ n) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 20) :
    |prodP n s| ≤ 21 ^ 20 * Real.exp 80 * (n : ℝ) ^ (-s) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hsplit : ∀ g : ℕ → ℝ, ∏ j ∈ Finset.Icc 1 (n - 1), g j =
      (∏ j ∈ Finset.Icc 1 20, g j) * ∏ j ∈ Finset.Icc 21 (n - 1), g j := fun g => by
    rw [← Finset.prod_union (Finset.disjoint_left.2 fun j h2 h3 => by
      simp only [Finset.mem_Icc] at h2 h3; omega)]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hsplit' : ∑ j ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / j =
      (∑ j ∈ Finset.Icc (1 : ℕ) 20, (1 : ℝ) / j) + ∑ j ∈ Finset.Icc 21 (n - 1), (1 : ℝ) / j := by
    rw [← Finset.sum_union (Finset.disjoint_left.2 fun j h2 h3 => by
      simp only [Finset.mem_Icc] at h2 h3; omega)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have h10 : (∑ j ∈ Finset.Icc (1 : ℕ) 20, (1 : ℝ) / j) ≤ 4 := by
    rw [show Finset.Icc (1 : ℕ) 20 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
      18, 19, 20} by decide]
    norm_num
  have hlog := log_le_harmonicSum (show 1 ≤ n by omega)
  rw [prodP, hsplit, abs_mul, Finset.abs_prod, Finset.abs_prod]
  have a1 : ∏ j ∈ Finset.Icc (1 : ℕ) 20, |1 - s / (j : ℝ)| ≤ 21 ^ 20 := by
    have hc : (Finset.Icc (1 : ℕ) 20).card = 20 := by decide
    calc ∏ j ∈ Finset.Icc (1 : ℕ) 20, |1 - s / (j : ℝ)| ≤ ∏ _j ∈ Finset.Icc (1 : ℕ) 20, (21 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j hj => ?_
          have h2 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
          have h3 : s / j ≤ 20 := (div_le_self h0 h2).trans h1
          have h4 : 0 ≤ s / j := by positivity
          rw [abs_le]; constructor <;> linarith
      _ = 21 ^ 20 := by rw [Finset.prod_const, hc]
  have a2 : ∏ j ∈ Finset.Icc 21 (n - 1), |1 - s / (j : ℝ)| ≤ Real.exp 80 * (n : ℝ) ^ (-s) := by
    calc ∏ j ∈ Finset.Icc 21 (n - 1), |1 - s / (j : ℝ)|
        ≤ ∏ j ∈ Finset.Icc 21 (n - 1), Real.exp (-(s * (1 / (j : ℝ)))) := by
          refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j hj => ?_
          have h2 : (21 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
          have h3 : s / j ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          rw [abs_of_nonneg (by linarith), mul_one_div]
          linarith [Real.add_one_le_exp (-(s / (j : ℝ)))]
      _ = Real.exp (-(s * ∑ j ∈ Finset.Icc 21 (n - 1), 1 / (j : ℝ))) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib, Finset.mul_sum]
      _ ≤ Real.exp (80 + Real.log n * -s) := by
          refine Real.exp_le_exp.2 ?_
          have : Real.log n - 4 ≤ ∑ j ∈ Finset.Icc 21 (n - 1), (1 : ℝ) / j := by linarith
          nlinarith
      _ = _ := by rw [Real.exp_add, Real.rpow_def_of_pos hn0]
  calc _ ≤ 21 ^ 20 * (Real.exp 80 * (n : ℝ) ^ (-s)) :=
        mul_le_mul a1 a2 (Finset.prod_nonneg fun j _ => abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem div_pow_le_choose (m : ℕ) : ∀ N : ℕ, m ≤ N → ((N : ℝ) / m) ^ m ≤ N.choose m := by
  induction m with
  | zero => intro N _; simp
  | succ m ih =>
    intro N hN
    obtain ⟨N, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
    have h1 := ih N (by omega)
    have h2 : (((N + 1).choose (m + 1) : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * N.choose m := by
      have := Nat.add_one_mul_choose_eq N m
      rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
      exact_mod_cast this.symm
    rw [h2, pow_succ, mul_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ h1) (by positivity)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    refine pow_le_pow_left₀ (by positivity) ?_ m
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hN' : (m : ℝ) ≤ N := by exact_mod_cast (show m ≤ N by omega)
    push_cast
    rw [div_le_div_iff₀ (by positivity) hm']
    nlinarith

/-- The estimate of the numerator behind `abs_prodP_le_pow`. -/
theorem prod_abs_sub_le {m : ℕ} {s : ℝ} (h1 : (m : ℝ) ≤ s) (h2 : s ≤ m + 1) (N : ℕ) (hN : m ≤ N) :
    ∏ i ∈ Finset.range N, |((i : ℝ) + 1) - s| ≤ m.factorial * (N - m).factorial := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one,
      ← Finset.prod_range_add_one_eq_factorial, ← Finset.prod_range_reflect]
    push_cast
    refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j hj => ?_
    rw [Finset.mem_range] at hj
    have e : ((m - 1 - j : ℕ) : ℝ) = m - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [e, abs_le]
    constructor <;> linarith
  | succ N hN ih =>
    have hN' : (m : ℝ) ≤ N := by exact_mod_cast hN
    rw [Finset.prod_range_succ, show N + 1 - m = (N - m) + 1 by omega, Nat.factorial_succ]
    push_cast
    rw [Nat.cast_sub hN]
    calc _ ≤ ((m.factorial : ℝ) * (N - m).factorial) * ((N : ℝ) - m + 1) := by
          refine mul_le_mul ih ?_ (abs_nonneg _) (by positivity)
          rw [abs_le]; constructor <;> linarith
      _ = _ := by ring

/-- The bound for `p` away from `x = 1`. It replaces the use of the Beta function in Lemma 2.1. -/
theorem abs_prodP_le_pow {n m : ℕ} (hm : m ≤ n - 1) {s : ℝ} (h1 : (m : ℝ) ≤ s)
    (h2 : s ≤ m + 1) : |prodP n s| ≤ ((m : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ m := by
  set N := n - 1 with hN
  have e : |prodP n s| = (∏ i ∈ Finset.range N, |((i : ℝ) + 1) - s|) / N.factorial := by
    rw [prodP, Finset.abs_prod, eq_div_iff (by positivity), ← Finset.prod_range_add_one_eq_factorial,
      ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, ← hN, Nat.add_sub_cancel]
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h3 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    rw [← abs_of_pos h3, ← abs_mul, abs_of_pos h3]
    congr 1
    field_simp
    ring
  have h3 := prod_abs_sub_le h1 h2 N hm
  have h4 := div_pow_le_choose m N hm
  have h5 : ((N.choose m : ℕ) : ℝ) * (m.factorial * (N - m).factorial) = N.factorial := by
    rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
  have h6 : (0 : ℝ) < N.choose m := by exact_mod_cast Nat.choose_pos hm
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [e, pow_zero, div_le_one (by positivity)]
    simpa using h3
  have hN0 : 0 < N := by omega
  rw [e, div_le_iff₀ (by positivity), ← h5]
  refine h3.trans ?_
  have h7 : 1 ≤ ((m : ℝ) / N) ^ m * N.choose m := by
    calc (1 : ℝ) = ((m : ℝ) / N) ^ m * ((N : ℝ) / m) ^ m := by
          rw [← mul_pow]; field_simp; simp
      _ ≤ _ := by gcongr
  have h8 : (0 : ℝ) ≤ m.factorial * (N - m).factorial := by positivity
  nlinarith

end SharpCriticalDimensionsStringResidues
