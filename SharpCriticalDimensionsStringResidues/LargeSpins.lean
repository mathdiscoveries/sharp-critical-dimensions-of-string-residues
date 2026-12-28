/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.GridSpins

/-!
# The large spins of the three families

Step 1 of the written proof. `P_n` is a positive multiple of a product over the grid. For `n ≥ 3`, `R_n` is a combination
of `x² P_n²`, `P_n²` and `P_n A_n` with positive coefficients, and `S_n = x² R_n + 3 R_n`. So `grid_spins` gives
formula (6.1) in the dimensions that Step 2 needs: for all large `n` and `3 ≤ D ≤ 2 k log n + 6`, every allowed
coefficient of `f_n` in the monic Gegenbauer basis with `J > √n log n / 20` is positive.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Finset Polynomial Filter Topology

/-- The multiplicities of `P_n A_n`: 1 at the two ends and 2 inside. -/
def endWeight (n j : ℕ) : ℕ := if j = 1 ∨ j = n - 1 then 1 else 2

theorem isWeight_one (n : ℕ) : IsWeight n 1 fun _ => 1 :=
  ⟨le_rfl, by norm_num, fun _ _ => ⟨le_rfl, le_rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩

theorem isWeight_two (n : ℕ) : IsWeight n 2 fun _ => 2 :=
  ⟨by norm_num, le_rfl, fun _ _ => ⟨by norm_num, le_rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩

theorem isWeight_end (n : ℕ) : IsWeight n 2 (endWeight n) := by
  refine ⟨by norm_num, le_rfl, fun j _ => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · unfold endWeight; split_ifs <;> norm_num
  · rw [mem_Icc] at hj
    exact ite_eq_right (by omega)
  · rw [mem_Icc] at hj
    unfold endWeight
    split_ifs <;> first | rfl | omega

theorem tVar_add_eq {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    tVar n + C (j : ℝ) = C ((n : ℝ) / 2) * (X - C (gridZero n j)) := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h1 : (j : ℝ) = n / 2 * (1 - gridZero n j) := by unfold gridZero; field_simp; ring
  rw [h1, tVar, C_mul, C_sub, C_1]
  ring

theorem polyP_grid {n : ℕ} (hn : 1 ≤ n) : polyP n = C (((n : ℝ) / 2) ^ (n - 1)) * gridProd n fun _ => 1 := by
  unfold polyP gridProd
  simp_rw [tVar_add_eq hn, pow_one]
  rw [prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel, C_pow]

theorem polyP_sq_grid {n : ℕ} (hn : 1 ≤ n) :
    polyP n ^ 2 = C ((((n : ℝ) / 2) ^ (n - 1)) ^ 2) * gridProd n fun _ => 2 := by
  rw [polyP_grid hn, mul_pow, ← C_pow]
  congr 1
  unfold gridProd
  rw [← prod_pow]
  simp

theorem polyP_mul_polyA_grid {n : ℕ} (hn : 3 ≤ n) :
    polyP n * polyA n = C (((n : ℝ) / 2) ^ (2 * n - 4)) * gridProd n (endWeight n) := by
  have h1 : Icc 1 (n - 1) = insert 1 (insert (n - 1) (Icc 2 (n - 2))) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  have h2 : (1 : ℕ) ∉ insert (n - 1) (Icc 2 (n - 2)) := by simp only [mem_Icc, mem_insert]; omega
  have h3 : n - 1 ∉ Icc 2 (n - 2) := by simp only [mem_Icc]; omega
  have h4 : ∀ j ∈ Icc 2 (n - 2), (X - C (gridZero n j)) ^ endWeight n j = (X - C (gridZero n j)) ^ 2 := by
    intro j hj
    rw [mem_Icc] at hj
    rw [endWeight, ite_eq_right (by omega)]
  unfold polyP polyA gridProd
  simp_rw [tVar_add_eq (by omega : 1 ≤ n)]
  rw [h1, prod_insert h2, prod_insert h3, prod_insert h2, prod_insert h3, prod_congr rfl h4,
    endWeight, endWeight, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl), prod_mul_distrib, prod_const,
    Nat.card_Icc, prod_pow, C_pow, show 2 * n - 4 = 2 + 2 * (n - 2 + 1 - 2) by omega, pow_add, pow_mul']
  ring

theorem gridDeg_end {n : ℕ} (hn : 3 ≤ n) : gridDeg n (endWeight n) = 2 * n - 4 := by
  have h1 : Icc 1 (n - 1) = insert 1 (insert (n - 1) (Icc 2 (n - 2))) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  have h2 : (1 : ℕ) ∉ insert (n - 1) (Icc 2 (n - 2)) := by simp only [mem_Icc, mem_insert]; omega
  have h3 : n - 1 ∉ Icc 2 (n - 2) := by simp only [mem_Icc]; omega
  have h4 : ∀ j ∈ Icc 2 (n - 2), endWeight n j = 2 := by
    intro j hj
    rw [mem_Icc] at hj
    exact ite_eq_right (by omega)
  unfold gridDeg
  rw [h1, sum_insert h2, sum_insert h3, sum_congr rfl h4, endWeight, endWeight, ite_eq_left (Or.inl rfl),
    ite_eq_left (Or.inr rfl), sum_const, Nat.card_Icc, smul_eq_mul]
  omega

/-- Multiplication by `x²` in Step 1 of the written proof. Only the leading term of the combination is kept.
-/
theorem monicCoeff_X_sq {d : ℝ} (hd : 3 ≤ d) (J : ℕ) (g : ℝ[X])
    (h2 : 0 ≤ monicCoeff d (J + 2) g) (h4 : 0 ≤ monicCoeff d (J + 4) g) :
    monicCoeff d J g ≤ monicCoeff d (J + 2) (X ^ 2 * g) := by
  have a := recCoeff_pos hd
  rw [pow_two, mul_assoc, monicCoeff_X_mul_succ, monicCoeff_X_mul_succ d (J + 2)]
  have h5 : monicCoeff d J g ≤ monicCoeff d (J + 1) (X * g) := by
    rw [monicCoeff_X_mul_succ]
    have := mul_nonneg (a (J + 1)).le h2
    linarith
  have h6 : 0 ≤ recCoeff d (J + 1 + 1) *
      (monicCoeff d (J + 2) g + recCoeff d (J + 2 + 1) * monicCoeff d (J + 2 + 2) g) :=
    mul_nonneg (a _).le (add_nonneg h2 (mul_nonneg (a _).le h4))
  linarith

/-- The weak inequality that also covers the even indices above the degree. -/
theorem monicCoeff_grid_nonneg {n k m J₀ : ℕ} {e : ℕ → ℕ} (he : IsWeight n k e) (hd : gridDeg n e % 2 = 0)
    (h : ∀ J, J₀ ≤ J → J ≤ gridDeg n e → J % 2 = gridDeg n e % 2 →
      0 < monicCoeff (2 * m + 3) J (gridProd n e)) {J : ℕ} (hJ : J₀ ≤ J) (hJ2 : J % 2 = 0) :
    0 ≤ monicCoeff (2 * m + 3) J (gridProd n e) := by
  by_cases hJ3 : J ≤ gridDeg n e
  · exact (h J hJ hJ3 (by omega)).le
  · refine (monicCoeff_eq_zero ?_ (gridProd_eval_neg he) (gridProd_natDegree n e).le (by omega)).ge
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith

/-- Step 1 of the written proof for `R_n`, in dimension `2 m + 3`. -/
theorem polyR_spins {n m J₀ : ℕ} (hn : 3 ≤ n)
    (h : ∀ e, IsWeight n 2 e → ∀ J, J₀ ≤ J → J ≤ gridDeg n e → J % 2 = gridDeg n e % 2 →
      0 < monicCoeff (2 * m + 3) J (gridProd n e)) :
    (∀ J, J₀ + 2 ≤ J → J % 2 = 0 → 0 ≤ monicCoeff (2 * m + 3) J (polyR n)) ∧
    ∀ J, J₀ + 2 ≤ J → J % 2 = 0 → J ≤ 2 * n → 0 < monicCoeff (2 * m + 3) J (polyR n) := by
  have hd : (3 : ℝ) ≤ 2 * m + 3 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
                                      linarith
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hD2 : gridDeg n (fun _ => 2) = 2 * n - 2 := by
    unfold gridDeg; rw [sum_const, Nat.card_Icc, smul_eq_mul]; omega
  have hDe := gridDeg_end hn
  have n2 : ∀ J, J₀ ≤ J → J % 2 = 0 → 0 ≤ monicCoeff (2 * m + 3) J (gridProd n fun _ => 2) :=
    fun J hJ hJ2 => monicCoeff_grid_nonneg (isWeight_two n) (by omega) (h _ (isWeight_two n)) hJ hJ2
  have ne : ∀ J, J₀ ≤ J → J % 2 = 0 → 0 ≤ monicCoeff (2 * m + 3) J (gridProd n (endWeight n)) :=
    fun J hJ hJ2 => monicCoeff_grid_nonneg (isWeight_end n) (by omega) (h _ (isWeight_end n)) hJ hJ2
  have c1 : 0 < (n : ℝ) ^ 2 / (4 * (n + 1)) * (((n : ℝ) / 2) ^ (n - 1)) ^ 2 := by positivity
  have c2 : 0 < (n : ℝ) * (7 * n + 8) / (4 * (n + 1)) * (((n : ℝ) / 2) ^ (n - 1)) ^ 2 := by positivity
  have c3 : 0 < (n : ℝ) * (n - 1) * (n - 2) * ((n : ℝ) / 2) ^ (2 * n - 4) := by
    have h1 : (0 : ℝ) < n - 1 := by linarith
    have h2 : (0 : ℝ) < n - 2 := by linarith
    positivity
  have hR : ∀ J, monicCoeff (2 * m + 3) J (polyR n) =
      (n : ℝ) ^ 2 / (4 * (n + 1)) * (((n : ℝ) / 2) ^ (n - 1)) ^ 2 *
        monicCoeff (2 * m + 3) J (X ^ 2 * gridProd n fun _ => 2) +
      (n : ℝ) * (7 * n + 8) / (4 * (n + 1)) * (((n : ℝ) / 2) ^ (n - 1)) ^ 2 *
        monicCoeff (2 * m + 3) J (gridProd n fun _ => 2) +
      (n : ℝ) * (n - 1) * (n - 2) * ((n : ℝ) / 2) ^ (2 * n - 4) *
        monicCoeff (2 * m + 3) J (gridProd n (endWeight n)) := by
    intro J
    rw [polyR_eq_sum hn, polyP_sq_grid (by omega), polyP_mul_polyA_grid hn, mul_left_comm (X ^ 2), map_add,
      map_add]
    simp only [monicCoeff_C_mul]
    ring
  have key : ∀ J, J₀ ≤ J → J % 2 = 0 →
      (n : ℝ) ^ 2 / (4 * (n + 1)) * (((n : ℝ) / 2) ^ (n - 1)) ^ 2 *
        monicCoeff (2 * m + 3) J (gridProd n fun _ => 2) +
      (n : ℝ) * (7 * n + 8) / (4 * (n + 1)) * (((n : ℝ) / 2) ^ (n - 1)) ^ 2 *
        monicCoeff (2 * m + 3) (J + 2) (gridProd n fun _ => 2) ≤ monicCoeff (2 * m + 3) (J + 2) (polyR n) := by
    intro J hJ hJ2
    have h1 := monicCoeff_X_sq hd J (gridProd n fun _ => 2) (n2 (J + 2) (by omega) (by omega))
      (n2 (J + 4) (by omega) (by omega))
    have h2 := mul_nonneg c3.le (ne (J + 2) (by omega) (by omega))
    have h3 := mul_le_mul_of_nonneg_left h1 c1.le
    rw [hR]
    linarith
  constructor
  · intro J hJ hJ2
    obtain ⟨i, rfl⟩ : ∃ i, J = i + 2 := ⟨J - 2, by omega⟩
    have h1 := mul_nonneg c1.le (n2 i (by omega) (by omega))
    have h2 := mul_nonneg c2.le (n2 (i + 2) (by omega) (by omega))
    linarith [key i (by omega) (by omega)]
  · intro J hJ hJ2 hJ3
    obtain ⟨i, rfl⟩ : ∃ i, J = i + 2 := ⟨J - 2, by omega⟩
    have h1 := mul_pos c1 (h _ (isWeight_two n) i (by omega) (by omega) (by omega))
    have h2 := mul_nonneg c2.le (n2 (i + 2) (by omega) (by omega))
    linarith [key i (by omega) (by omega)]

/-- Step 1 of the written proof for `S_n`, in dimension `2 m + 3`. -/
theorem polyS_spins {n m J₀ : ℕ}
    (h0 : ∀ J, J₀ ≤ J → J % 2 = 0 → 0 ≤ monicCoeff (2 * m + 3) J (polyR n))
    (h1 : ∀ J, J₀ ≤ J → J % 2 = 0 → J ≤ 2 * n → 0 < monicCoeff (2 * m + 3) J (polyR n)) :
    ∀ J, J₀ + 2 ≤ J → J % 2 = 0 → J ≤ 2 * n + 2 → 0 < monicCoeff (2 * m + 3) J (polyS n) := by
  have hd : (3 : ℝ) ≤ 2 * m + 3 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
                                      linarith
  intro J hJ hJ2 hJ3
  obtain ⟨i, rfl⟩ : ∃ i, J = i + 2 := ⟨J - 2, by omega⟩
  have h2 := monicCoeff_X_sq hd i (polyR n) (h0 (i + 2) (by omega) (by omega))
    (h0 (i + 4) (by omega) (by omega))
  have h3 := h1 i (by omega) (by omega) (by omega)
  have h4 := h0 (i + 2) (by omega) (by omega)
  rw [polyS, show (X ^ 2 + 3 : ℝ[X]) * polyR n = X ^ 2 * polyR n + C 3 * polyR n by
    rw [show (C 3 : ℝ[X]) = 3 from rfl]; ring, map_add, monicCoeff_C_mul]
  linarith

/-- Formula (6.1) of the written proof, up to the upper end `2 k log n + 6` of the window. -/
theorem large_spins (f : Family) : ∀ᶠ n : ℕ in atTop, ∀ D : ℝ, 3 ≤ D → D ≤ 2 * rate f * Real.log n + 6 →
    ∀ J, IsAllowed f n J → √n * Real.log n / 20 < J → 0 < monicResidue f n D J := by
  filter_upwards [grid_spins, tendsto_logN.eventually_ge_atTop 400, eventually_ge_atTop 4] with n hg hL hn
  intro D hD3 hD J hJ hJb
  have hr := rate_mem f
  have hrL : 1 * Real.log n ≤ rate f * Real.log n := by gcongr; exact hr.1
  set m := ⌈rate f * Real.log n + 3 / 2⌉₊ with hm
  have hm1 : rate f * Real.log n + 3 / 2 ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < rate f * Real.log n + 3 / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hm3 : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hsq : 1 ≤ √(n : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ n)
  have hbig : 400 ≤ √(n : ℝ) * Real.log n := by nlinarith
  refine monicResidue_pos_of_le f (by omega) hD3 (d := 2 * m + 3) (by linarith) le_rfl hJ ?_
  intro i hi hai
  have hib : √n * Real.log n / 20 < i := by
    have : (J : ℝ) ≤ i := by exact_mod_cast hi
    linarith
  unfold monicResidue
  -- the starting index for the products over the grid
  have start : ∀ j : ℕ, i - 4 ≤ j → √n * Real.log n / 40 ≤ j := by
    intro j hj
    have : (i : ℝ) ≤ j + 4 := by exact_mod_cast (by omega : i ≤ j + 4)
    linarith
  have hi4 : 4 ≤ i := by
    have : (4 : ℝ) < i := by linarith
    exact_mod_cast this.le
  cases f with
  | P =>
    have hdeg : gridDeg n (fun _ => 1) = n - 1 := by
      unfold gridDeg; rw [sum_const, Nat.card_Icc, smul_eq_mul]; omega
    have hai' : i ≤ n - 1 ∧ i % 2 = (n - 1) % 2 := hai
    have h1 := hg 1 _ (isWeight_one n) m hm3 (by rw [Nat.cast_one]; simp only [rate] at hm2; linarith) i
      (start i (by omega)) (by omega) (by omega)
    rw [residuePoly, polyP_grid (by omega), monicCoeff_C_mul]
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  | R =>
    have hai' : i ≤ 2 * n ∧ i % 2 = 0 := hai
    exact (polyR_spins (J₀ := i - 4) (by omega) fun e he j hj hj2 hj3 => hg 2 e he m hm3
      (by simp only [rate] at hm2; push_cast; linarith) j (start j hj) hj2 hj3).2 i (by omega) hai'.2 hai'.1
  | S =>
    have hai' : i ≤ 2 * n + 2 ∧ i % 2 = 0 := hai
    have h1 := polyR_spins (J₀ := i - 4) (by omega) fun e he j hj hj2 hj3 => hg 2 e he m hm3
      (by simp only [rate] at hm2; push_cast; linarith) j (start j hj) hj2 hj3
    exact polyS_spins h1.1 h1.2 i (by omega) hai'.2 hai'.1

end SharpCriticalDimensionsStringResidues
