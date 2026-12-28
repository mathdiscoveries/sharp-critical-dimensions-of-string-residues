/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.ChebyshevSums
public import SharpCriticalDimensionsStringResidues.Renewal
public import SharpCriticalDimensionsStringResidues.Tail
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# High spins

For all large `n`, all integers `1 ≤ m ≤ 100 (1 + log n)` and all multiplicities `e` as in `IsWeight`, the coefficient
of spin `J` of `gridProd n e` in dimension `2 m + 3` is positive if `n^(15/16) ≤ J ≤ deg` and `J` has the parity of the
degree. The recursion of `monicCoeff_gridProd_pos` is fed into `renewal_pos` with `R = 1 - n^(-1/8)` and weights cut
off at `n^(3/16)`. The requirements on `n` and `m` are collected in `HighScale`, with `q = n^(1/16)`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial Finset Filter Topology

theorem sum_inv_quad (M : ℕ) : ∑ i ∈ Icc 1 M, 1 / (4 * (i : ℝ) ^ 2 - 1) = 1 / 2 - 1 / (2 * (2 * (M : ℝ) + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    have h1 : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * ((M : ℝ) + 1) + 1) ≠ 0 := by positivity
    rw [show 4 * ((M : ℝ) + 1) ^ 2 - 1 = (2 * M + 1) * (2 * (M + 1) + 1) by ring]
    field_simp
    ring

theorem sum_inv_quad_tail {j M : ℕ} (h : j ≤ M) :
    ∑ i ∈ Ioc j M, 1 / (4 * (i : ℝ) ^ 2 - 1) ≤ 1 / (2 * (2 * (j : ℝ) + 1)) := by
  have h1 : ∑ i ∈ Icc 1 M, 1 / (4 * (i : ℝ) ^ 2 - 1) =
      ∑ i ∈ Icc 1 j, 1 / (4 * (i : ℝ) ^ 2 - 1) + ∑ i ∈ Ioc j M, 1 / (4 * (i : ℝ) ^ 2 - 1) := by
    rw [← sum_union (disjoint_left.2 fun x hx hx' => by
      rw [mem_Icc] at hx; rw [mem_Ioc] at hx'; omega)]
    congr 1
    ext x; rw [mem_union, mem_Icc, mem_Icc, mem_Ioc]; omega
  rw [sum_inv_quad, sum_inv_quad] at h1
  have h2 : (0 : ℝ) ≤ 1 / (2 * (2 * (M : ℝ) + 1)) := by positivity
  linarith

theorem sum_index_div (M : ℕ) :
    ∑ i ∈ Icc 1 M, (i : ℝ) * (1 / (4 * (i : ℝ) ^ 2 - 1)) ≤ (1 + Real.log M) / 3 := by
  have h1 := harmonic_le_one_add_log M
  rw [harmonic_eq_sum_Icc] at h1
  push_cast at h1
  refine le_trans ?_ (div_le_div_of_nonneg_right h1 (by norm_num))
  rw [sum_div]
  refine sum_le_sum fun i hi => ?_
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.1 hi).1
  rw [mul_one_div, inv_eq_one_div, div_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith

/-- The numerical facts about `q = n^(1/16)` that the high spins need. -/
structure HighScale (n m : ℕ) (q : ℝ) : Prop where
  pow_eq : q ^ 16 = n
  hundred : 100 ≤ q
  log_le : 100 * (1 + Real.log n) ≤ q
  exp_le : 3 * (n : ℝ) ^ 2 * (n + 1) ^ 4 ≤ Real.exp q
  one_le : 1 ≤ m
  m_le : (m : ℝ) ≤ q

section
variable {n k m : ℕ} {e : ℕ → ℕ} {q β : ℝ}

/-- The first few coefficients of the recursion are nonnegative. -/
theorem recWeight_nonneg (hs : HighScale n m q) (he : IsWeight n k e) (hn : 3 ≤ n)
    (h0 : 0 ≤ β) (h1 : β ≤ 1) {i : ℕ} (hi : 1 ≤ i) (hiq : (i : ℝ) ≤ q ^ 3) : 0 ≤ recWeight n e m β i := by
  have h := (abs_le.1 (abs_recWeight_sub he hn hs.one_le hi h0 h1)).1
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast he.one_le
  have hq := hs.hundred
  have hi2 : (i : ℝ) ^ 2 ≤ q ^ 6 := by
    calc (i : ℝ) ^ 2 ≤ (q ^ 3) ^ 2 := by gcongr
      _ = _ := by ring
  have h2 : 21 * (i : ℝ) ^ 2 + m ≤ k * n / (4 * (i : ℝ) ^ 2 - 1) := by
    rw [le_div_iff₀ (by nlinarith)]
    have h3 : 21 * (i : ℝ) ^ 2 + m ≤ 22 * q ^ 6 := by
      have : q ≤ q ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
      linarith [hs.m_le]
    calc (21 * (i : ℝ) ^ 2 + m) * (4 * (i : ℝ) ^ 2 - 1) ≤ 22 * q ^ 6 * (4 * q ^ 6) := by
          gcongr
          · nlinarith
          · linarith
      _ = 88 * q ^ 12 := by ring
      _ ≤ q ^ 4 * q ^ 12 := by
          gcongr
          calc (88 : ℝ) ≤ 100 ^ 4 := by norm_num
            _ ≤ q ^ 4 := by gcongr
      _ = 1 * n := by rw [← hs.pow_eq]; ring
      _ ≤ _ := by gcongr
  linarith

theorem ratio_bounds (hq : 100 ≤ q) : 0 < 1 - 1 / q ^ 2 ∧ 1 - 1 / q ^ 2 ≤ 1 ∧ 9999 / 10000 ≤ 1 - 1 / q ^ 2 := by
  have h1 : 1 / q ^ 2 ≤ 1 / 100 ^ 2 := by gcongr
  have h2 : 0 ≤ 1 / q ^ 2 := by positivity
  have h3 : (1 : ℝ) / 100 ^ 2 = 1 / 10000 := by norm_num
  rw [h3] at h1
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The weights used in `renewal_pos`. -/
def cutWeight (n : ℕ) (e : ℕ → ℕ) (m : ℕ) (β q : ℝ) (i : ℕ) : ℝ :=
  if 1 ≤ i ∧ i ≤ ⌊q ^ 3⌋₊ then recWeight n e m β i * (1 - 1 / q ^ 2) ^ i else 0

theorem cutWeight_nonneg (hs : HighScale n m q) (he : IsWeight n k e) (hn : 3 ≤ n)
    (h0 : 0 ≤ β) (h1 : β ≤ 1) (i : ℕ) : 0 ≤ cutWeight n e m β q i := by
  have hq := hs.hundred
  rw [cutWeight]
  split_ifs with h
  · exact mul_nonneg (recWeight_nonneg hs he hn h0 h1 h.1
      ((Nat.cast_le.2 h.2).trans (Nat.floor_le (by positivity)))) (pow_nonneg (ratio_bounds hq).1.le _)
  · exact le_rfl

theorem cutWeight_mass (hs : HighScale n m q) (he : IsWeight n k e) (hn : 3 ≤ n)
    (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    (k : ℝ) * n / 2 - q ^ 15 / 2 ≤ ∑ i ∈ Icc 1 ⌊q ^ 3⌋₊, cutWeight n e m β q i := by
  have hq := hs.hundred
  have hq0 : 0 < q := by linarith
  obtain ⟨hR0, hR1, -⟩ := ratio_bounds hq
  set M := ⌊q ^ 3⌋₊ with hM
  have hM1 : (M : ℝ) ≤ q ^ 3 := Nat.floor_le (by positivity)
  have hM2 : q ^ 3 ≤ M + 1 := (Nat.lt_floor_add_one _).le
  have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast he.le_two
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hterm : ∀ i ∈ Icc 1 M, k * n * (1 / (4 * (i : ℝ) ^ 2 - 1))
      - k * n * (1 / q ^ 2) * ((i : ℝ) * (1 / (4 * (i : ℝ) ^ 2 - 1))) - 22 * q ^ 6 ≤ cutWeight n e m β q i := by
    intro i hi
    rw [mem_Icc] at hi
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
    have hiM : (i : ℝ) ≤ q ^ 3 := (Nat.cast_le.2 hi.2).trans hM1
    rw [cutWeight, ite_eq_left hi]
    have h := (abs_le.1 (abs_recWeight_sub he hn hs.one_le hi.1 h0 h1)).1
    have hR : 1 - i * (1 / q ^ 2) ≤ (1 - 1 / q ^ 2) ^ i := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / q ^ 2) by linarith) i
      calc _ = 1 + (i : ℝ) * -(1 / q ^ 2) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have hRi1 : (1 - 1 / q ^ 2) ^ i ≤ 1 := pow_le_one₀ hR0.le hR1
    have hRi0 : 0 ≤ (1 - 1 / q ^ 2) ^ i := pow_nonneg hR0.le _
    have h3 : 21 * (i : ℝ) ^ 2 + m ≤ 22 * q ^ 6 := by
      have : q ≤ q ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
      have hi2 : (i : ℝ) ^ 2 ≤ q ^ 6 := by
        calc (i : ℝ) ^ 2 ≤ (q ^ 3) ^ 2 := by gcongr
          _ = _ := by ring
      linarith [hs.m_le]
    have h4 : 0 ≤ k * n / (4 * (i : ℝ) ^ 2 - 1) := div_nonneg (by positivity) (by nlinarith)
    have h5 : (k * n / (4 * (i : ℝ) ^ 2 - 1) - 22 * q ^ 6) * (1 - 1 / q ^ 2) ^ i ≤
        recWeight n e m β i * (1 - 1 / q ^ 2) ^ i := mul_le_mul_of_nonneg_right (by linarith) hRi0
    have h6 := mul_le_mul_of_nonneg_left hR h4
    have h7 : 22 * q ^ 6 * (1 - 1 / q ^ 2) ^ i ≤ 22 * q ^ 6 := mul_le_of_le_one_right (by positivity) hRi1
    calc _ = k * n / (4 * (i : ℝ) ^ 2 - 1) * (1 - i * (1 / q ^ 2)) - 22 * q ^ 6 := by ring
      _ ≤ _ := by linarith
  refine le_trans ?_ (sum_le_sum hterm)
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_inv_quad, sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]
  have hlogM : Real.log M ≤ Real.log n := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h]; simp only [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg n
    · refine Real.log_le_log (by exact_mod_cast h) (hM1.trans ?_)
      rw [← hs.pow_eq]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : ∑ i ∈ Icc 1 M, (i : ℝ) * (1 / (4 * (i : ℝ) ^ 2 - 1)) ≤ q / 300 := by
    refine (sum_index_div M).trans ?_
    linarith [hs.log_le]
  have hkn : (k : ℝ) * n ≤ 2 * q ^ 16 := by rw [hs.pow_eq]; gcongr
  have h3 : k * n * (1 / q ^ 2) * ∑ i ∈ Icc 1 M, (i : ℝ) * (1 / (4 * (i : ℝ) ^ 2 - 1)) ≤ q ^ 15 / 150 := by
    calc _ ≤ 2 * q ^ 16 * (1 / q ^ 2) * (q / 300) := by
          have : 0 ≤ ∑ i ∈ Icc 1 M, (i : ℝ) * (1 / (4 * (i : ℝ) ^ 2 - 1)) := sum_nonneg fun i hi => by
            have hi' : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.1 hi).1
            exact mul_nonneg (by linarith) (one_div_nonneg.2 (by nlinarith))
          gcongr
      _ = _ := by field_simp; ring
  have h4 : (k : ℝ) * n * (1 / (2 * (2 * M + 1))) ≤ q ^ 13 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    calc (k : ℝ) * n ≤ 2 * q ^ 16 := hkn
      _ = q ^ 13 * (2 * q ^ 3) := by ring
      _ ≤ _ := by
          have : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
          gcongr; linarith
  have h5 : (M : ℝ) * (22 * q ^ 6) ≤ 22 * q ^ 9 := by
    calc _ ≤ q ^ 3 * (22 * q ^ 6) := by gcongr
      _ = _ := by ring
  have h6 : q ^ 13 ≤ q ^ 15 / 10000 := by
    rw [le_div_iff₀ (by norm_num)]
    calc q ^ 13 * 10000 = q ^ 13 * 100 ^ 2 := by norm_num
      _ ≤ q ^ 13 * q ^ 2 := by gcongr
      _ = _ := by ring
  have h7 : 22 * q ^ 9 ≤ 22 * q ^ 13 := by
    have := pow_le_pow_right₀ (show 1 ≤ q by linarith) (show 9 ≤ 13 by norm_num)
    linarith
  have h8 : 0 ≤ q ^ 15 := by positivity
  linarith

theorem cutWeight_tail (hs : HighScale n m q) (he : IsWeight n k e) (hn : 3 ≤ n)
    (h0 : 0 ≤ β) (h1 : β ≤ 1) {j : ℕ} (hj : 1 ≤ j) :
    (1 + (j : ℝ)) * ∑ i ∈ Ioc j ⌊q ^ 3⌋₊, cutWeight n e m β q i ≤ k * n / 3 + 44 * q ^ 12 := by
  have hq := hs.hundred
  obtain ⟨hR0, hR1, -⟩ := ratio_bounds hq
  set M := ⌊q ^ 3⌋₊ with hM
  have hM1 : (M : ℝ) ≤ q ^ 3 := Nat.floor_le (by positivity)
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hkn : 0 ≤ (k : ℝ) * n := by positivity
  rcases le_or_gt j M with hjM | hjM
  · have hjq : (j : ℝ) ≤ q ^ 3 := (Nat.cast_le.2 hjM).trans hM1
    have hterm : ∀ i ∈ Ioc j M, cutWeight n e m β q i ≤ k * n * (1 / (4 * (i : ℝ) ^ 2 - 1)) + 22 * q ^ 6 := by
      intro i hi
      rw [mem_Ioc] at hi
      have hiM : (i : ℝ) ≤ q ^ 3 := (Nat.cast_le.2 hi.2).trans hM1
      rw [cutWeight, ite_eq_left ⟨by omega, hi.2⟩]
      have h := (abs_le.1 (abs_recWeight_sub he hn hs.one_le (show 1 ≤ i by omega) h0 h1)).2
      have h3 : 21 * (i : ℝ) ^ 2 + m ≤ 22 * q ^ 6 := by
        have : q ≤ q ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
        have hi2 : (i : ℝ) ^ 2 ≤ q ^ 6 := by
          calc (i : ℝ) ^ 2 ≤ (q ^ 3) ^ 2 := by gcongr
            _ = _ := by ring
        linarith [hs.m_le]
      refine (mul_le_of_le_one_right (recWeight_nonneg hs he hn h0 h1 (by omega) hiM)
        (pow_le_one₀ hR0.le hR1)).trans ?_
      rw [mul_one_div]; linarith
    have h2 := sum_le_sum hterm
    rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ioc, nsmul_eq_mul] at h2
    have h3 : ((M - j : ℕ) : ℝ) ≤ q ^ 3 := (Nat.cast_le.2 (Nat.sub_le M j)).trans hM1
    have h4 : ∑ i ∈ Ioc j M, cutWeight n e m β q i ≤ k * n * (1 / (2 * (2 * j + 1))) + q ^ 3 * (22 * q ^ 6) := by
      refine h2.trans ?_
      gcongr
      exact sum_inv_quad_tail hjM
    have h5 : (1 + (j : ℝ)) * (1 / (2 * (2 * j + 1))) ≤ 1 / 3 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hq3 : 1 ≤ q ^ 3 := one_le_pow₀ (by linarith)
    calc _ ≤ (1 + (j : ℝ)) * (k * n * (1 / (2 * (2 * j + 1))) + q ^ 3 * (22 * q ^ 6)) := by gcongr
      _ = k * n * ((1 + (j : ℝ)) * (1 / (2 * (2 * j + 1)))) + (1 + j) * (q ^ 3 * (22 * q ^ 6)) := by ring
      _ ≤ k * n * (1 / 3) + (q ^ 3 + q ^ 3) * (q ^ 3 * (22 * q ^ 6)) := by gcongr
      _ = _ := by ring
  · rw [Ioc_eq_empty_of_le hjM.le, sum_empty, mul_zero]; positivity

theorem cutWeight_one (hs : HighScale n m q) (he : IsWeight n k e) (hn : 3 ≤ n)
    (h0 : 0 ≤ β) (h1 : β ≤ 1) : (k : ℝ) * n * (33 / 100) ≤ cutWeight n e m β q 1 := by
  have hq := hs.hundred
  obtain ⟨hR0, hR1, hR2⟩ := ratio_bounds hq
  have hM : 1 ≤ ⌊q ^ 3⌋₊ := Nat.le_floor (by simpa using one_le_pow₀ (by linarith : 1 ≤ q))
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast he.one_le
  rw [cutWeight, ite_eq_left ⟨le_rfl, hM⟩, pow_one]
  have h := (abs_le.1 (abs_recWeight_sub he hn hs.one_le le_rfl h0 h1)).1
  norm_num at h
  have h2 : 100000 * q ≤ k * n := by
    calc 100000 * q ≤ q ^ 15 * q := by
          gcongr
          calc (100000 : ℝ) ≤ 100 ^ 15 := by norm_num
            _ ≤ q ^ 15 := by gcongr
      _ = 1 * n := by rw [← hs.pow_eq]; ring
      _ ≤ _ := by gcongr
  have h3 : (k : ℝ) * n * (3333 / 10000) ≤ recWeight n e m β 1 := by
    have := hs.m_le
    linarith
  have h4 : 0 ≤ (k : ℝ) * n := by positivity
  calc (k : ℝ) * n * (33 / 100) ≤ k * n * (3333 / 10000) * (9999 / 10000) := by linarith
    _ ≤ _ := mul_le_mul h3 hR2 (by norm_num) (le_trans (by positivity) h3)

/-- High spins, for one product and one `n`. -/
theorem high_spin_pos (hs : HighScale n m q) (he : IsWeight n k e) (hn : 3 ≤ n) {J K : ℕ}
    (hK : gridDeg n e = J + 2 * K) (hJ : q ^ 15 ≤ J) : 0 < monicCoeff (2 * m + 3) J (gridProd n e) := by
  have hq := hs.hundred
  have hq0 : 0 < q := by linarith
  have hn0 : (0 : ℝ) < n := by positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast he.one_le
  have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast he.le_two
  have hdeg : (gridDeg n e : ℝ) ≤ k * n := by
    have : gridDeg n e ≤ k * n := by
      rw [gridDeg]
      refine (sum_le_card_nsmul _ _ k fun j hj => (he.bound j hj).2).trans ?_
      rw [Nat.card_Icc, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast this
  have hKr : (J : ℝ) + 2 * K ≤ k * n := by
    rw [hK] at hdeg; push_cast at hdeg; exact hdeg
  have hKn : (K : ℝ) ≤ n := by
    have : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    nlinarith
  refine monicCoeff_gridProd_pos he (by omega) hs.one_le hK fun β h0 h1 d hd0 hrec => ?_
  obtain ⟨hR0, hR1, -⟩ := ratio_bounds hq
  have hη : (K : ℝ) * (3 * n * Real.exp (-q)) * (K + 1) ^ 3 * (K + 1) ≤ 1 := by
    calc (K : ℝ) * (3 * n * Real.exp (-q)) * (K + 1) ^ 3 * (K + 1) ≤
        n * (3 * n * Real.exp (-q)) * (n + 1) ^ 3 * (n + 1) := by gcongr
      _ = 3 * (n : ℝ) ^ 2 * (n + 1) ^ 4 * Real.exp (-q) := by ring
      _ ≤ Real.exp q * Real.exp (-q) := by gcongr; exact hs.exp_le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hη0 : 0 ≤ (K : ℝ) * (3 * n * Real.exp (-q)) * (K + 1) ^ 3 := by positivity
  have hη1 : (K : ℝ) * (3 * n * Real.exp (-q)) * (K + 1) ^ 3 ≤ 1 :=
    (le_mul_of_one_le_right hη0 (by have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
                                    linarith)).trans hη
  refine renewal_pos (e := recWeight n e m β) (P := cutWeight n e m β q) (M := ⌊q ^ 3⌋₊) (C := 3) (η := 3 * n * Real.exp (-q))
    (A := k * n / 3 + 44 * q ^ 12) hR0 (by positivity) (by positivity) hd0 (fun l _ _ => hrec l)
    (cutWeight_nonneg hs he hn h0 h1) ?_ ?_ (fun j hj => cutWeight_tail hs he hn h0 h1 hj) ?_
  · intro i hi hiK
    rw [cutWeight]
    split_ifs with h
    · have : 0 ≤ 3 * (n : ℝ) * Real.exp (-q) := by positivity
      linarith
    · have hiM : ⌊q ^ 3⌋₊ < i := by
        by_contra h'; exact h ⟨hi, by omega⟩
      have hiq : q ^ 3 ≤ i := ((Nat.floor_lt (by positivity)).1 hiM).le
      have h2 : (1 - 1 / q ^ 2) ^ i ≤ Real.exp (-q) := by
        have h3 : 1 - 1 / q ^ 2 ≤ Real.exp (-(1 / q ^ 2)) := by
          have := Real.add_one_le_exp (-(1 / q ^ 2)); linarith
        calc (1 - 1 / q ^ 2) ^ i ≤ Real.exp (-(1 / q ^ 2)) ^ i := by gcongr
          _ = Real.exp (i * -(1 / q ^ 2)) := by rw [← Real.exp_nat_mul]
          _ ≤ _ := by
              refine Real.exp_le_exp.2 ?_
              have : q ^ 3 * (1 / q ^ 2) ≤ i * (1 / q ^ 2) := by gcongr
              have e1 : q ^ 3 * (1 / q ^ 2) = q := by field_simp
              linarith
      have h3 := (abs_le.1 (abs_recWeight_le he (by omega : 1 ≤ n) hs.one_le (i := i) h0 h1)).1
      have h4 : (m : ℝ) ≤ n := by
        rw [← hs.pow_eq]
        exact hs.m_le.trans (le_self_pow₀ (by linarith) (by norm_num))
      have h5 : 0 ≤ (1 - 1 / q ^ 2) ^ i := pow_nonneg hR0.le _
      have h6 : -(3 * n) * (1 - 1 / q ^ 2) ^ i ≤ recWeight n e m β i * (1 - 1 / q ^ 2) ^ i :=
        mul_le_mul_of_nonneg_right (by linarith) h5
      have h7 : 3 * n * (1 - 1 / q ^ 2) ^ i ≤ 3 * n * Real.exp (-q) := by gcongr
      linarith
  · refine le_trans ?_ (cutWeight_mass hs he hn h0 h1)
    linarith
  · have h2 := cutWeight_one hs he hn h0 h1
    have h3 : 10000 * q ^ 12 ≤ (k : ℝ) * n := by
      calc 10000 * q ^ 12 ≤ q ^ 4 * q ^ 12 := by
            gcongr
            calc (10000 : ℝ) ≤ 100 ^ 4 := by norm_num
              _ ≤ q ^ 4 := by gcongr
        _ = 1 * (n : ℝ) := by rw [← hs.pow_eq]; ring
        _ ≤ _ := by gcongr
    have h4 : (1 : ℝ) ≤ q ^ 12 := one_le_pow₀ (by linarith)
    push_cast
    linarith

end

/-- The scale `q = n^(1/16)` satisfies the requirements for large `n`, for all `m` of the size of `log n`. -/
theorem eventually_highScale : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 100 * (1 + Real.log n) →
    HighScale n m ((n : ℝ) ^ (1 / 16 : ℝ)) := by
  have h1 : ∀ᶠ L : ℝ in atTop, 100 ≤ Real.exp (L / 16) ∧ 100 * (1 + L) ≤ Real.exp (L / 16) ∧
      Real.log 48 + 6 * L ≤ Real.exp (L / 16) := by
    have hT : Tendsto (fun L : ℝ => L / 16) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hT
    have h2 := h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 3200 by norm_num))
    filter_upwards [h2, eventually_ge_atTop (max 100 (Real.log 48))] with L h3 hL
    have hL1 := (le_max_left _ _).trans hL
    have hL2 := (le_max_right _ _).trans hL
    simp only [Function.comp, pow_one] at h3
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)] at h3
    refine ⟨by linarith, by linarith, by linarith⟩
  filter_upwards [tendsto_logN.eventually h1, eventually_ge_atTop 1] with n hn hn1 m hm1 hm2
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have e : (n : ℝ) ^ (1 / 16 : ℝ) = Real.exp (Real.log n / 16) := by
    rw [rpow_eq_exp_log hn1]; congr 1; ring
  refine ⟨?_, ?_, ?_, ?_, hm1, ?_⟩
  · rw [e, ← Real.exp_nat_mul]
    push_cast
    rw [mul_div_cancel₀ _ (by norm_num), Real.exp_log (by linarith)]
  · rw [e]; exact hn.1
  · rw [e]; exact hn.2.1
  · rw [e]
    refine le_trans ?_ (Real.exp_le_exp.2 hn.2.2)
    rw [Real.exp_add, Real.exp_log (by norm_num), show (6 : ℝ) * Real.log n = ((6 : ℕ) : ℝ) * Real.log n by norm_num,
      Real.exp_nat_mul, Real.exp_log (by linarith)]
    calc 3 * (n : ℝ) ^ 2 * (n + 1) ^ 4 ≤ 3 * (n : ℝ) ^ 2 * (n + n) ^ 4 := by gcongr
      _ = _ := by ring
  · rw [e]; exact hm2.trans hn.2.1

end SharpCriticalDimensionsStringResidues
