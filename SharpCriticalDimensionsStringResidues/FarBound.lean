/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.Profile
public import SharpCriticalDimensionsStringResidues.ProductCompare
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The product far from the real peak

At `s = σ + i τ` with `N ≥ 1` and `1 ≤ σ ≤ N`, the product `∏_{1 ≤ j ≤ N} |1 - s / j|` is at most
`(p / N)^p exp (2 |τ| (1 + log N))`, where `p` is the integer part of `σ`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Finset

theorem prod_Icc_cast (M : ℕ) : ∏ i ∈ Icc 1 M, (i : ℝ) = M.factorial := by
  induction M with
  | zero => simp
  | succ M ih => rw [prod_Icc_succ_top (by omega), ih, Nat.factorial_succ]; push_cast; ring

theorem prod_add_le (M : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∏ i ∈ Icc 1 M, ((i : ℝ) + r) ≤ M.factorial * Real.exp (r * (1 + Real.log M)) := by
  have h1 : ∏ i ∈ Icc 1 M, ((i : ℝ) + r) ≤ ∏ i ∈ Icc 1 M, ((i : ℝ) * Real.exp (r * (i : ℝ)⁻¹)) := by
    refine prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
    have hi' : (0 : ℝ) < i := by exact_mod_cast (mem_Icc.1 hi).1
    have h2 := Real.add_one_le_exp (r * (i : ℝ)⁻¹)
    calc (i : ℝ) + r = i * (r * (i : ℝ)⁻¹ + 1) := by field_simp; ring
      _ ≤ _ := by gcongr
  refine h1.trans ?_
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
  have h2 := harmonic_le_one_add_log M
  rw [harmonic_eq_sum_Icc] at h2
  push_cast at h2
  have h3 : ∏ i ∈ Icc 1 M, (i : ℝ) = M.factorial := by
    exact prod_Icc_cast M
  rw [h3]
  gcongr

theorem prod_norm_sub_le {N p : ℕ} (hp : p ≤ N) {s : ℂ} (h1 : (p : ℝ) ≤ s.re) (h2 : s.re ≤ p + 1) :
    ∏ j ∈ Icc 1 N, ‖(j : ℂ) - s‖ ≤
      (∏ i ∈ Icc 1 p, ((i : ℝ) + |s.im|)) * ∏ i ∈ Icc 1 (N - p), ((i : ℝ) + |s.im|) := by
  have hj : ∀ j : ℕ, ‖(j : ℂ) - s‖ ≤ |j - s.re| + |s.im| := by
    intro j
    have := Complex.norm_le_abs_re_add_abs_im ((j : ℂ) - s)
    simpa using this
  have hsplit : Icc 1 N = Icc 1 p ∪ Ioc p N := by
    ext x; rw [mem_union, mem_Icc, mem_Icc, mem_Ioc]; omega
  rw [hsplit, prod_union (disjoint_left.2 fun x hx hx' => by
    rw [mem_Icc] at hx; rw [mem_Ioc] at hx'; omega)]
  refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => norm_nonneg _) (prod_nonneg fun _ _ => by positivity)
  · have e : ∏ i ∈ Icc 1 p, ((i : ℝ) + |s.im|) = ∏ j ∈ Icc 1 p, (((p + 1 - j : ℕ) : ℝ) + |s.im|) := by
      refine prod_nbij' (fun j => p + 1 - j) (fun j => p + 1 - j) ?_ ?_ ?_ ?_ ?_ <;> intro j hj <;>
        rw [mem_Icc] at hj
      · rw [mem_Icc]; omega
      · rw [mem_Icc]; omega
      · omega
      · omega
      · rw [show p + 1 - (p + 1 - j) = j by omega]
    rw [e]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj' => (hj j).trans ?_
    rw [mem_Icc] at hj'
    have h3 : (j : ℝ) ≤ p := by exact_mod_cast hj'.2
    rw [abs_of_nonpos (by linarith), Nat.cast_sub (by omega)]
    push_cast
    linarith
  · have e : ∏ i ∈ Icc 1 (N - p), ((i : ℝ) + |s.im|) = ∏ j ∈ Ioc p N, (((j - p : ℕ) : ℝ) + |s.im|) := by
      refine prod_nbij' (fun j => j + p) (fun j => j - p) ?_ ?_ ?_ ?_ ?_ <;> intro j hj
      · rw [mem_Icc] at hj; rw [mem_Ioc]; omega
      · rw [mem_Ioc] at hj; rw [mem_Icc]; omega
      · omega
      · rw [mem_Ioc] at hj; omega
      · rw [Nat.add_sub_cancel]
    rw [e]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj' => (hj j).trans ?_
    rw [mem_Ioc] at hj'
    have h3 : (p : ℝ) + 1 ≤ j := by exact_mod_cast hj'.1
    rw [abs_of_nonneg (by linarith), Nat.cast_sub hj'.1.le]
    linarith

/-- The far bound for the product with simple factors. -/
theorem norm_wprod_one_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (h0 : 1 ≤ s.re) (hs : s.re ≤ N) :
    ‖wprod N (fun _ => 1) s‖ ≤ ((⌊s.re⌋₊ : ℝ) / N) ^ ⌊s.re⌋₊ * Real.exp (2 * |s.im| * (1 + Real.log N)) := by
  set p := ⌊s.re⌋₊ with hp
  have h1 : (p : ℝ) ≤ s.re := Nat.floor_le (by linarith)
  have h2 : s.re ≤ p + 1 := (Nat.lt_floor_add_one _).le
  have hp1 : 1 ≤ p := Nat.le_floor (by simpa using h0)
  have hpN : p ≤ N := by exact_mod_cast h1.trans hs
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
  have h3 : ‖wprod N (fun _ => 1) s‖ = (∏ j ∈ Icc 1 N, ‖(j : ℂ) - s‖) / N.factorial := by
    have h4 : (N.factorial : ℝ) = ∏ j ∈ Icc 1 N, (j : ℝ) := by
      exact (prod_Icc_cast N).symm
    rw [wprod, norm_prod, h4, ← prod_div_distrib]
    refine prod_congr rfl fun j hj => ?_
    have hj0 : (j : ℂ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by have := (mem_Icc.1 hj).1; omega)
    rw [pow_one, show (1 - s / j : ℂ) = (j - s) / j by field_simp, norm_div, Complex.norm_natCast]
  have h5 := prod_norm_sub_le hpN h1 h2
  have h6 := prod_add_le p (abs_nonneg s.im)
  have h7 := prod_add_le (N - p) (abs_nonneg s.im)
  have hl1 : Real.log p ≤ Real.log N := Real.log_le_log hp0 (by exact_mod_cast hpN)
  have hl2 : Real.log ((N - p : ℕ) : ℝ) ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos (N - p) with h | h
    · rw [h]; simp only [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg N
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.sub_le N p)
  have h8 := div_pow_le_choose p N hpN
  have h9 : ((p.factorial : ℝ) * (N - p).factorial) / N.factorial ≤ (p / N) ^ p := by
    rw [Nat.cast_choose ℝ hpN] at h8
    have h10 := inv_anti₀ (by positivity) h8
    rw [inv_div, ← inv_pow, inv_div] at h10
    exact h10
  rw [h3]
  calc (∏ j ∈ Icc 1 N, ‖(j : ℂ) - s‖) / N.factorial
      ≤ ((p.factorial * Real.exp (|s.im| * (1 + Real.log p))) *
        ((N - p).factorial * Real.exp (|s.im| * (1 + Real.log ((N - p : ℕ) : ℝ))))) / N.factorial := by
        refine div_le_div_of_nonneg_right (h5.trans ?_) (by positivity)
        exact mul_le_mul h6 h7 (prod_nonneg fun _ _ => by positivity) (by positivity)
    _ ≤ ((p.factorial * Real.exp (|s.im| * (1 + Real.log N))) *
        ((N - p).factorial * Real.exp (|s.im| * (1 + Real.log N)))) / N.factorial := by gcongr
    _ = (p.factorial : ℝ) * (N - p).factorial / N.factorial * Real.exp (2 * |s.im| * (1 + Real.log N)) := by
        rw [show 2 * |s.im| * (1 + Real.log N) = |s.im| * (1 + Real.log N) + |s.im| * (1 + Real.log N) by ring,
          Real.exp_add]; ring
    _ ≤ _ := by gcongr

end SharpCriticalDimensionsStringResidues
