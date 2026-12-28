/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.ProductCompare
public import SharpCriticalDimensionsStringResidues.WeightedProduct
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The saddle point

Bounds for the slope and the curvature of the weighted product, with multiplicities as in `IsWeight`, at a real point
`s₀ ≤ 1 - 1 / 10^4`, and the choice of `s₀` for the contour integral: it solves one real equation, by the intermediate
value theorem.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Finset

theorem sum_shift_ge_log (N : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    Real.log ((N + 1 + A) / (1 + A)) ≤ ∑ j ∈ Icc 1 N, 1 / ((j : ℝ) + A) := by
  induction N with
  | zero => simp [div_self (show 1 + A ≠ 0 by positivity)]
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    have h1 : ((N : ℝ) + 1 + 1 + A) / (1 + A) = (N + 1 + A) / (1 + A) * (1 + 1 / (N + 1 + A)) := by
      field_simp; ring
    rw [h1, Real.log_mul (by positivity) (by positivity)]
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / ((N : ℝ) + 1 + A) by positivity)
    linarith

theorem sum_shift_sq_le (N : ℕ) {s : ℝ} (hs : s < 1) :
    ∑ j ∈ Icc 1 N, 1 / ((j : ℝ) - s) ^ 2 ≤ (1 / (1 - s)) ^ 2 + 1 / (1 - s) := by
  have key : ∀ N : ℕ, 1 ≤ N → ∑ j ∈ Icc 1 N, 1 / ((j : ℝ) - s) ^ 2 ≤
      (1 / (1 - s)) ^ 2 + 1 / (1 - s) - 1 / (N - s) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
      rw [sum_Icc_succ_top (by omega)]
      push_cast
      have h1 : 1 / ((N : ℝ) + 1 - s) ^ 2 ≤ 1 / (N - s) - 1 / (N + 1 - s) := by
        rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by nlinarith) (by nlinarith)]
        nlinarith
      linarith
  have h1 : 0 < 1 - s := by linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Icc_eq_empty_of_lt one_pos, sum_empty]; positivity
  · have := key N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h2 : 0 < 1 / ((N : ℝ) - s) := by apply one_div_pos.2; linarith
    linarith

variable {n k : ℕ} {e : ℕ → ℕ}

theorem slopeSum_lower (he : IsWeight n k e) (hn : 1 ≤ n) {A s : ℝ} (hA : 0 ≤ A) (h1 : -A ≤ s) (h2 : s < 1) :
    Real.log ((n + A) / (1 + A)) ≤ slopeSum (n - 1) e s := by
  have h3 := sum_shift_ge_log (n - 1) hA
  rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel] at h3
  refine h3.trans (sum_le_sum fun j hj => ?_)
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
  have hb : (1 : ℝ) ≤ e j := by exact_mod_cast (he.bound j hj).1
  exact div_le_div₀ (by linarith) hb (by linarith) (by linarith)

theorem slopeSum_upper (he : IsWeight n k e) (hn : 2 ≤ n) {s : ℝ} (h2 : s ≤ 1 - 1 / 10 ^ 4) :
    slopeSum (n - 1) e s ≤ k * Real.log n + 20002 := by
  have hk : (k : ℝ) ≤ 2 := by exact_mod_cast he.le_two
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : Icc 1 (n - 1) = insert 1 (Icc 2 (n - 1)) := by
    ext j; rw [mem_insert, mem_Icc, mem_Icc]; omega
  rw [slopeSum, h1, sum_insert (by simp)]
  have h3 : (e 1 : ℝ) / ((1 : ℕ) - s) ≤ 20000 := by
    have hb : (e 1 : ℝ) ≤ k := by exact_mod_cast (he.bound 1 (mem_Icc.2 (by omega))).2
    rw [Nat.cast_one, div_le_iff₀ (by norm_num at h2; linarith)]
    norm_num at h2
    linarith
  have h4 : ∑ j ∈ Icc 2 (n - 1), (e j : ℝ) / (j - s) ≤ k * (1 + Real.log n) := by
    have h5 : ∑ j ∈ Icc 2 (n - 1), (e j : ℝ) / (j - s) ≤ ∑ j ∈ Icc 2 (n - 1), k * ((j : ℝ) - 1)⁻¹ := by
      refine sum_le_sum fun j hj => ?_
      rw [mem_Icc] at hj
      have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj.1
      have hb : (e j : ℝ) ≤ k := by exact_mod_cast (he.bound j (mem_Icc.2 (by omega))).2
      rw [← div_eq_mul_inv]
      exact div_le_div₀ hk0 hb (by linarith) (by norm_num at h2; linarith)
    refine h5.trans ?_
    rw [← mul_sum]
    gcongr
    have h6 : ∑ j ∈ Icc 2 (n - 1), ((j : ℝ) - 1)⁻¹ = ∑ i ∈ Icc 1 (n - 2), ((i : ℝ))⁻¹ := by
      refine sum_nbij' (fun j => j - 1) (fun i => i + 1) ?_ ?_ ?_ ?_ ?_ <;> intro j hj <;> rw [mem_Icc] at hj
      · rw [mem_Icc]; omega
      · rw [mem_Icc]; omega
      · omega
      · omega
      · rw [Nat.cast_sub (by omega)]; simp
    have h7 := harmonic_le_one_add_log (n - 2)
    rw [harmonic_eq_sum_Icc] at h7
    push_cast at h7
    rw [h6]
    refine h7.trans ?_
    rcases Nat.eq_zero_or_pos (n - 2) with h | h
    · rw [h]; simp only [Nat.cast_zero, Real.log_zero]; have := Real.log_natCast_nonneg n; linarith
    · gcongr
      exact_mod_cast Nat.sub_le n 2
  linarith

theorem slopeSum_lower_right (he : IsWeight n k e) (hn : 4 ≤ n) {s : ℝ} (h0 : 0 ≤ s) (h2 : s < 1) :
    k * (Real.log n - 2) ≤ slopeSum (n - 1) e s := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := sum_shift_ge_log (n - 2) (le_refl (0 : ℝ))
  rw [Nat.cast_sub (by omega)] at h1
  simp only [add_zero, div_one] at h1
  have h3 : Icc 1 (n - 2) = insert 1 (Icc 2 (n - 2)) := by
    ext j; rw [mem_insert, mem_Icc, mem_Icc]; omega
  rw [h3, sum_insert (by simp)] at h1
  have h4 : ∑ j ∈ Icc 2 (n - 2), (k : ℝ) * (1 / j) ≤ slopeSum (n - 1) e s := by
    rw [slopeSum]
    refine le_trans (sum_le_sum fun j hj => ?_) (sum_le_sum_of_subset_of_nonneg
      (s := Icc 2 (n - 2)) (fun j hj => by rw [mem_Icc] at hj ⊢; omega) fun j hj _ => ?_)
    · rw [he.inner j hj]
      have hj' : (2 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left hk0 (by linarith) (by linarith)
    · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  rw [← mul_sum] at h4
  have h5 : Real.log n - 1 ≤ Real.log (n - 2 + 1) := by
    have h6 : Real.log n - Real.log (n - 2 + 1) ≤ 1 := by
      rw [← Real.log_div (by linarith) (by linarith)]
      refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
      rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]; linarith
    linarith
  push_cast at h1
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hk0) h4
  linarith

/-- The curvature times `1 + |s|` is bounded by a constant. -/
theorem curvSum_le (he : IsWeight n k e) {s : ℝ} (h2 : s ≤ 1 - 1 / 10 ^ 4) :
    curvSum (n - 1) e s * (1 + |s|) ≤ 1300000000 := by
  norm_num at h2
  have h1 := sum_shift_sq_le (n - 1) (show s < 1 by linarith)
  have h3 : ∑ j ∈ Icc 1 (n - 1), (e j : ℝ) / (j - s) ^ 2 ≤ 2 * ∑ j ∈ Icc 1 (n - 1), 1 / ((j : ℝ) - s) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hb : (e j : ℝ) ≤ 2 := by exact_mod_cast (he.bound j hj).2.trans he.le_two
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hb (sq_nonneg _)
  set t := 1 / (1 - s) with ht
  have hs : 0 < 1 - s := by linarith
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 10000 := by rw [ht, div_le_iff₀ hs]; linarith
  have hts : t * (1 - s) = 1 := by rw [ht]; field_simp
  have h4 : curvSum (n - 1) e s ≤ 6 * (t ^ 2 + t) := by rw [curvSum]; linarith
  rcases le_total s 0 with h | h
  · rw [abs_of_nonpos h]
    calc _ ≤ 6 * (t ^ 2 + t) * (1 + -s) := by gcongr; linarith
      _ = 6 * (t + 1) * (t * (1 - s)) := by ring
      _ ≤ _ := by rw [hts]; linarith
  · rw [abs_of_nonneg h]
    calc _ ≤ 6 * (t ^ 2 + t) * 2 := by gcongr; linarith
      _ ≤ 6 * (10000 ^ 2 + 10000) * 2 := by gcongr
      _ ≤ _ := by norm_num

theorem continuousOn_slopeSum (N : ℕ) (e : ℕ → ℕ) (b : ℝ) (hb : b < 1) (a : ℝ) :
    ContinuousOn (slopeSum N e) (Set.Icc a b) := by
  unfold slopeSum
  refine continuousOn_finsetSum _ fun j hj => ?_
  refine ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
  have := hx.2
  linarith

/-- The slope is of the order of `log n` on the whole range of saddle points. -/
theorem slopeSum_order (he : IsWeight n k e) (hn : 2 ≤ n) {q : ℝ} (hq1 : 1 ≤ q) (hq : q ^ 32 = n)
    (hL : 10 ^ 7 ≤ Real.log n) {s : ℝ} (h1 : -q ^ 28 ≤ s) (h2 : s ≤ 1 - 1 / 10 ^ 4) :
    Real.log n / 20 ≤ slopeSum (n - 1) e s ∧ slopeSum (n - 1) e s ≤ 201 / 100 * Real.log n := by
  have hk : (k : ℝ) ≤ 2 := by exact_mod_cast he.le_two
  constructor
  · refine le_trans ?_ (slopeSum_lower he (by omega) (show 0 ≤ q ^ 28 by positivity) h1 (by
      norm_num at h2; linarith))
    have h3 : (1 : ℝ) ≤ q ^ 28 := one_le_pow₀ hq1
    have h4 : q ^ 32 / (2 * q ^ 28) ≤ (n + q ^ 28) / (1 + q ^ 28) := by
      rw [← hq]
      exact div_le_div₀ (by positivity) (by linarith [show 0 < q ^ 28 by positivity]) (by positivity) (by linarith)
    have h5 := Real.log_le_log (by positivity) h4
    refine le_trans ?_ h5
    have h6 : Real.log n = 32 * Real.log q := by rw [← hq, Real.log_pow]; norm_num
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    have := Real.log_two_lt_d9
    rw [h6] at hL ⊢
    linarith
  · refine (slopeSum_upper he hn h2).trans ?_
    have : (k : ℝ) * Real.log n ≤ 2 * Real.log n := by gcongr
    linarith

/-- The choice of the real point of comparison. -/
theorem exists_saddle (he : IsWeight n k e) (hn : 4 ≤ n) {q : ℝ} (hq1 : 1 ≤ q) (hq : q ^ 32 = n)
    (hL : 10 ^ 7 ≤ Real.log n) {m ν : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ k * Real.log n + 4) (hν0 : 0 ≤ ν)
    (hν1 : √n * Real.log n / 40 ≤ ν) (hν2 : ν ≤ 2 * q ^ 30) :
    ∃ s : ℝ, -q ^ 28 ≤ s ∧ s ≤ 1 - 1 / 10 ^ 4 ∧
      slopeSum (n - 1) e s * n / 2 * (√(1 + (ν / (slopeSum (n - 1) e s * n / 2)) ^ 2) - 1)
        + slopeSum (n - 1) e s * s = m := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast he.one_le
  have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast he.le_two
  have hS : (1 : ℝ) ≤ q ^ 28 := one_le_pow₀ hq1
  set H : ℝ → ℝ := fun s => slopeSum (n - 1) e s * n / 2 *
    (√(1 + (ν / (slopeSum (n - 1) e s * n / 2)) ^ 2) - 1) + slopeSum (n - 1) e s * s with hH
  have hord := fun s h1 h2 => slopeSum_order he (by omega : 2 ≤ n) hq1 hq hL (s := s) h1 h2
  have hle : -q ^ 28 ≤ (1 - 1 / 10 ^ 4 : ℝ) := by norm_num; linarith
  have hcont : ContinuousOn H (Set.Icc (-q ^ 28) (1 - 1 / 10 ^ 4)) := by
    have h1 := continuousOn_slopeSum (n - 1) e (1 - 1 / 10 ^ 4) (by norm_num) (-q ^ 28)
    have h2 : ∀ s ∈ Set.Icc (-q ^ 28) (1 - 1 / 10 ^ 4 : ℝ), slopeSum (n - 1) e s * n / 2 ≠ 0 := by
      intro s hs
      have := (hord s hs.1 hs.2).1
      have : 0 < slopeSum (n - 1) e s := by linarith
      positivity
    have h3 : ContinuousOn (fun s => slopeSum (n - 1) e s * n / 2) (Set.Icc (-q ^ 28) (1 - 1 / 10 ^ 4)) :=
      (h1.mul continuousOn_const).div_const 2
    exact (h3.mul ((Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.add ((continuousOn_const.div h3 h2).pow 2))).sub continuousOn_const)).add
      (h1.mul continuousOn_id)
  have hleft : H (-q ^ 28) ≤ m := by
    obtain ⟨b1, -⟩ := hord (-q ^ 28) le_rfl hle
    refine le_trans ?_ hm0
    simp only [hH]
    set S := slopeSum (n - 1) e (-q ^ 28)
    have hS2 : 2 ≤ S := by linarith
    set a := S * n / 2 with ha
    have ha0 : 0 < a := by positivity
    have h1 : √(1 + (ν / a) ^ 2) - 1 ≤ (ν / a) ^ 2 / 2 := by
      have := Real.sqrt_one_add_le (show -1 ≤ (ν / a) ^ 2 by nlinarith [sq_nonneg (ν / a)])
      linarith
    have h2 : a * (√(1 + (ν / a) ^ 2) - 1) ≤ S * q ^ 28 := by
      calc a * (√(1 + (ν / a) ^ 2) - 1) ≤ a * ((ν / a) ^ 2 / 2) := by gcongr
        _ = ν ^ 2 / (S * n) := by rw [ha]; field_simp
        _ ≤ S * q ^ 28 := by
            rw [div_le_iff₀ (by positivity)]
            calc ν ^ 2 ≤ (2 * q ^ 30) ^ 2 := by gcongr
              _ = 2 * 2 * q ^ 60 := by ring
              _ ≤ S * S * q ^ 60 := by gcongr
              _ = _ := by rw [← hq]; ring
    linarith
  have hright : m ≤ H (1 - 1 / 10 ^ 4) := by
    obtain ⟨b1, b2⟩ := hord (1 - 1 / 10 ^ 4) hle le_rfl
    have b3 := slopeSum_lower_right he hn (show (0 : ℝ) ≤ 1 - 1 / 10 ^ 4 by norm_num) (by norm_num)
    simp only [hH]
    set S := slopeSum (n - 1) e (1 - 1 / 10 ^ 4)
    have hS2 : 0 < S := by linarith
    set a := S * n / 2 with ha
    have ha0 : 0 < a := by positivity
    have h1 : 24 / 100000 / n ≤ √(1 + (ν / a) ^ 2) - 1 := by
      have h2 : 1 + 24 / 100000 / n ≤ √(1 + (ν / a) ^ 2) := by
        refine Real.le_sqrt_of_sq_le ?_
        have h3 : 6 / 10000 / n ≤ (ν / a) ^ 2 := by
          have h4 : (√n * Real.log n / 40) ^ 2 ≤ ν ^ 2 := by
            have := Real.log_natCast_nonneg n
            gcongr
          have h5 : (√n * Real.log n / 40) ^ 2 = n * Real.log n ^ 2 / 1600 := by
            rw [div_pow, mul_pow, Real.sq_sqrt hn0.le]; norm_num
          rw [h5] at h4
          rw [div_pow, div_le_div_iff₀ hn0 (by positivity), ha]
          have h6 : S ^ 2 ≤ (201 / 100 * Real.log n) ^ 2 := by gcongr
          calc 6 / 10000 * (S * n / 2) ^ 2 = 6 / 40000 * n ^ 2 * S ^ 2 := by ring
            _ ≤ 6 / 40000 * n ^ 2 * (201 / 100 * Real.log n) ^ 2 := by gcongr
            _ ≤ n * Real.log n ^ 2 / 1600 * n := by
                have : 0 ≤ (n : ℝ) ^ 2 * Real.log n ^ 2 := by positivity
                linarith
            _ ≤ _ := by gcongr
        have hn1 : (4 : ℝ) ≤ n := by exact_mod_cast hn
        have h7 : (24 / 100000 / (n : ℝ)) ^ 2 ≤ 1 / 100000 / n := by
          rw [div_pow, div_le_div_iff₀ (by positivity) hn0]
          nlinarith
        have h8 : 2 * (24 / 100000 / (n : ℝ)) + 1 / 100000 / n ≤ 6 / 10000 / n := by
          rw [mul_div_assoc', ← add_div]; gcongr; norm_num
        nlinarith
      linarith
    have h2 : S * (12 / 100000) ≤ a * (√(1 + (ν / a) ^ 2) - 1) := by
      calc S * (12 / 100000) = a * (24 / 100000 / n) := by rw [ha]; field_simp; ring
        _ ≤ _ := by gcongr
    have h3 : (k : ℝ) * (Real.log n - 2) * (100002 / 100000) ≤ S * (100002 / 100000) := by gcongr
    have h4 : 1 * Real.log n ≤ k * Real.log n := by gcongr
    norm_num at h2 h3 ⊢
    linarith
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc hle hcont ⟨hleft, hright⟩
  exact ⟨s, hs.1, hs.2, hs'⟩

end SharpCriticalDimensionsStringResidues
