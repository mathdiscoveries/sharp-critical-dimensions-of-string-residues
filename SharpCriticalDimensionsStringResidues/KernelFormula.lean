/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.Monic
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# The coefficients of a product of linear factors as power series coefficients

For `D = 2 m + 3` with `m ≥ 1` and `J ≤ N`, the coefficient of the monic harmonic `m_J` in `∏_{r < N} (x - z_r)` is one
coefficient of an explicit polynomial: put `x = (ω + 1/ω) / 2`, multiply by `ω^N`, and multiply by a kernel that
depends only on `J` and `m`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial

/-- The product `∏_{r < N} (x - z_r)`. -/
def linProd (z : ℕ → ℝ) (N : ℕ) : ℝ[X] := ∏ r ∈ Finset.range N, (X - C (z r))

/-- The polynomial `ω^N ∏_{r < N} ((ω + 1/ω) / 2 - z_r)` in `ω`. -/
def hatProd (z : ℕ → ℝ) (N : ℕ) : ℝ[X] :=
  ∏ r ∈ Finset.range N, (C (1 / 2) * (1 + X ^ 2) - C (z r) * X)

/-- The ratio `(J + i)! (J + m)! / (J! (J + m + i)!)`, a moment of a Beta law. -/
def betaRatio (m J i : ℕ) : ℝ :=
  ((J + i).factorial * (J + m).factorial : ℝ) / (J.factorial * (J + m + i).factorial)

/-- The coefficients of the kernel, those of a terminating hypergeometric series. -/
def kerCoeff (m J i : ℕ) : ℝ := (-1) ^ i * ((m - 1).choose i : ℝ) * betaRatio m J i

/-- The kernel as a polynomial in `ω²`, without the factor `2^J (1 - ω²)`. -/
def kerPoly (m J : ℕ) : ℝ[X] := ∑ i ∈ Finset.range m, C (kerCoeff m J i) * X ^ i

theorem betaRatio_zero (m J : ℕ) : betaRatio m J 0 = 1 := by
  rw [betaRatio]; simp only [Nat.add_zero]; field_simp

theorem kerPoly_coeff {m : ℕ} (hm : 1 ≤ m) (J i : ℕ) : (kerPoly m J).coeff i = kerCoeff m J i := by
  rw [kerPoly, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [kerCoeff, Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem choose_step {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    ((m - 1).choose (i + 1) : ℝ) * (i + 1) = (m - 1).choose i * ((m : ℝ) - 1 - i) := by
  have h := Nat.choose_succ_right_eq (m - 1) i
  rcases le_or_gt i (m - 1) with hi | hi
  · have h' : (((m - 1).choose (i + 1) * (i + 1) : ℕ) : ℝ) = ((m - 1).choose i * (m - 1 - i) : ℕ) := by
      rw [h]
    push_cast [Nat.cast_sub hi, Nat.cast_sub hm] at h'
    exact h'
  · rw [Nat.choose_eq_zero_of_lt hi, Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem betaRatio_step₁ (m J i : ℕ) :
    betaRatio m (J + 1) (i + 1) = betaRatio m (J + 1) i * ((J + 2 + i) / (J + 2 + m + i)) := by
  rw [betaRatio, betaRatio, show J + 1 + (i + 1) = (J + 1 + i) + 1 by ring,
    show J + 1 + m + (i + 1) = (J + 1 + m + i) + 1 by ring, Nat.factorial_succ (J + 1 + i),
    Nat.factorial_succ (J + 1 + m + i)]
  push_cast
  have h : (J : ℝ) + 2 + m + i ≠ 0 := by positivity
  have h' : (J : ℝ) + 1 + m + i + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem betaRatio_step₂ (m J i : ℕ) :
    betaRatio m J (i + 1) = betaRatio m (J + 1) i * ((J + 1) / (J + 1 + m)) := by
  rw [betaRatio, betaRatio, show J + (i + 1) = J + 1 + i by ring,
    show J + m + (i + 1) = J + 1 + m + i by ring, show J + 1 + m = (J + m) + 1 by ring,
    Nat.factorial_succ J, Nat.factorial_succ (J + m)]
  push_cast
  have h : (J : ℝ) + m + 1 ≠ 0 := by positivity
  have h' : (J : ℝ) + 1 + m ≠ 0 := by positivity
  field_simp
  ring

theorem betaRatio_step₃ (m J i : ℕ) : betaRatio m (J + 1) i =
    betaRatio m J i * ((J + 1 + i) * (J + 1 + m) / ((J + 1) * (J + 1 + m + i))) := by
  rw [betaRatio, betaRatio, show J + 1 + i = (J + i) + 1 by ring,
    show J + 1 + m = (J + m) + 1 by ring, show J + m + 1 + i = (J + m + i) + 1 by ring,
    Nat.factorial_succ J, Nat.factorial_succ (J + m), Nat.factorial_succ (J + i),
    Nat.factorial_succ (J + m + i)]
  push_cast
  have h : (J : ℝ) + m + i + 1 ≠ 0 := by positivity
  have h' : (J : ℝ) + 1 + m + i ≠ 0 := by positivity
  field_simp
  ring

/-- The contiguous relation of the kernels in positive spin. -/
theorem kerPoly_rec {m : ℕ} (hm : 1 ≤ m) (J : ℕ) : (1 + X) * kerPoly m (J + 1) =
    kerPoly m J + C (4 * recCoeff (2 * m + 3) (J + 1)) * (X * kerPoly m (J + 2)) := by
  ext i
  rw [add_mul, one_mul, coeff_add, coeff_add, coeff_C_mul]
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  cases i with
  | zero => simp [kerPoly_coeff hm, kerCoeff, betaRatio_zero]
  | succ i =>
    rw [coeff_X_mul, coeff_X_mul, kerPoly_coeff hm, kerPoly_coeff hm, kerPoly_coeff hm, kerPoly_coeff hm,
      kerCoeff, kerCoeff, kerCoeff, kerCoeff, betaRatio_step₁, betaRatio_step₂, betaRatio_step₃ m (J + 1),
      recCoeff_succ, pow_succ]
    have h := choose_step hm i
    have h1 : ((m - 1).choose (i + 1) : ℝ) = (m - 1).choose i * ((m : ℝ) - 1 - i) / (i + 1) := by
      rw [← h]; field_simp
    rw [h1]
    push_cast
    generalize betaRatio m (J + 1) i = u
    generalize ((m - 1).choose i : ℝ) = c
    generalize ((-1 : ℝ)) ^ i = s
    rw [show 2 * (J : ℝ) + (2 * m + 3) - 1 = 2 * (J + 1 + m) by ring,
      show 2 * (J : ℝ) + (2 * m + 3) + 1 = 2 * (J + 2 + m) by ring,
      show (J : ℝ) + 1 + 1 = J + 2 by ring, show (J : ℝ) + (2 * m + 3) - 2 = J + 2 * m + 1 by ring]
    have a1 : (J : ℝ) + 2 + m + i ≠ 0 := by positivity
    have a2 : (J : ℝ) + 1 + m ≠ 0 := by positivity
    have a3 : (J : ℝ) + 2 + m ≠ 0 := by positivity
    have a6 : (J : ℝ) + 2 ≠ 0 := by positivity
    have a7 : (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- The contiguous relation of the kernels in spin 0. -/
theorem kerPoly_rec_zero {m : ℕ} (hm : 1 ≤ m) : (1 + X) * kerPoly m 0 =
    1 + C (4 * recCoeff (2 * m + 3) 0) * (X * kerPoly m 1) := by
  ext i
  rw [add_mul, one_mul, coeff_add, coeff_add, coeff_C_mul]
  cases i with
  | zero => simp [kerPoly_coeff hm, kerCoeff, betaRatio_zero]
  | succ i =>
    rw [coeff_X_mul, coeff_X_mul, kerPoly_coeff hm, kerPoly_coeff hm, kerPoly_coeff hm,
      kerCoeff, kerCoeff, kerCoeff, betaRatio_step₂, betaRatio_step₃ m 0,
      recCoeff_zero, pow_succ]
    have h := choose_step hm i
    have h1 : ((m - 1).choose (i + 1) : ℝ) = (m - 1).choose i * ((m : ℝ) - 1 - i) / (i + 1) := by
      rw [← h]; field_simp
    rw [h1, coeff_one, ite_eq_right (Nat.succ_ne_zero i)]
    push_cast
    generalize betaRatio m 0 i = u
    generalize ((m - 1).choose i : ℝ) = c
    generalize ((-1 : ℝ)) ^ i = s
    rw [show 2 * (m : ℝ) + 3 - 1 = 2 * (m + 1) by ring, show (0 : ℝ) + 1 + m + i = m + 1 + i by ring,
      show (0 : ℝ) + 1 + m = m + 1 by ring]
    have a1 : (m : ℝ) + 1 + i ≠ 0 := by positivity
    have a2 : (m : ℝ) + 1 ≠ 0 := by positivity
    have a7 : (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- The kernel in the variable `ω`. -/
def kernelW (m J : ℕ) : ℝ[X] := C (2 ^ J) * ((1 - X ^ 2) * expand ℝ 2 (kerPoly m J))

theorem kernelW_rec {m : ℕ} (hm : 1 ≤ m) (J : ℕ) : C (1 / 2) * (1 + X ^ 2) * kernelW m (J + 1) =
    kernelW m J + C (recCoeff (2 * m + 3) (J + 1)) * (X ^ 2 * kernelW m (J + 2)) := by
  have h := congrArg (expand ℝ 2) (kerPoly_rec hm J)
  simp only [map_mul, map_add, map_one, expand_X, expand_C] at h
  have e1 : (C (2 ^ (J + 1)) : ℝ[X]) = C (2 ^ J) * C 2 := by rw [← C_mul, pow_succ]
  have e2 : (C (2 ^ (J + 2)) : ℝ[X]) = C (2 ^ J) * C 4 := by rw [← C_mul, pow_add]; norm_num
  have e3 : (C (1 / 2) * C 2 : ℝ[X]) = 1 := by rw [← C_mul]; norm_num
  have e4 : (C (4 * recCoeff (2 * m + 3) (J + 1)) : ℝ[X]) =
      C 4 * C (recCoeff (2 * m + 3) (J + 1)) := by rw [← C_mul]
  rw [kernelW, kernelW, kernelW, e1, e2]
  linear_combination C (2 ^ J) * (1 - X ^ 2) * h
    + C (2 ^ J) * (1 - X ^ 2) * (1 + X ^ 2) * expand ℝ 2 (kerPoly m (J + 1)) * e3

theorem kernelW_rec_zero {m : ℕ} (hm : 1 ≤ m) : C (1 / 2) * (1 + X ^ 2) * kernelW m 0 =
    C (1 / 2) * (1 - X ^ 2) + C (recCoeff (2 * m + 3) 0) * (X ^ 2 * kernelW m 1) := by
  have h := congrArg (expand ℝ 2) (kerPoly_rec_zero hm)
  simp only [map_mul, map_add, map_one, expand_X, expand_C] at h
  have e3 : (C (1 / 2) * C 4 : ℝ[X]) = C 2 := by rw [← C_mul]; norm_num
  have e4 : (C (4 * recCoeff (2 * m + 3) 0) : ℝ[X]) =
      C 4 * C (recCoeff (2 * m + 3) 0) := by rw [← C_mul]
  have e5 : (C (2 ^ 0) : ℝ[X]) = 1 := by simp
  have e6 : (C (2 ^ 1) : ℝ[X]) = C 2 := by simp
  rw [kernelW, kernelW, e5, e6]
  linear_combination C (1 / 2) * (1 - X ^ 2) * h
    + (1 - X ^ 2) * C (recCoeff (2 * m + 3) 0) * X ^ 2 * expand ℝ 2 (kerPoly m 1) * e3

theorem hatFactor_natDegree (a : ℝ) : (C (1 / 2) * (1 + X ^ 2) - C a * X : ℝ[X]).natDegree ≤ 2 := by
  compute_degree

theorem hatProd_natDegree (z : ℕ → ℝ) (N : ℕ) : (hatProd z N).natDegree ≤ 2 * N := by
  rw [hatProd]
  refine (natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 2 fun r _ => hatFactor_natDegree _).trans ?_
  rw [Finset.card_range, smul_eq_mul, mul_comm]

theorem hatProd_reflect (z : ℕ → ℝ) (N : ℕ) : reflect (2 * N) (hatProd z N) = hatProd z N := by
  induction N with
  | zero => simp [hatProd]
  | succ N ih =>
    have h1 : hatProd z (N + 1) = hatProd z N * (C (1 / 2) * (1 + X ^ 2) - C (z N) * X) := by
      rw [hatProd, Finset.prod_range_succ]; rfl
    rw [h1, show 2 * (N + 1) = 2 * N + 2 by ring,
      reflect_mul _ _ (hatProd_natDegree z N) (hatFactor_natDegree _), ih]
    congr 1
    ext i
    rw [coeff_reflect]
    rcases Nat.lt_or_ge 2 i with hi | hi
    · rw [revAt_eq_self_of_lt hi]
    · rw [revAt_le hi]
      interval_cases i <;> simp [coeff_X, coeff_one, coeff_X_pow]

/-- `hatProd` is a palindrome; this is the case that the recursion in spin 0 needs. -/
theorem hatProd_symm (z : ℕ → ℝ) (N : ℕ) :
    (hatProd z N * (C (1 / 2) * (1 - X ^ 2))).coeff (N + 1) = 0 := by
  have h : ∀ i, i ≤ 2 * N → (hatProd z N).coeff (2 * N - i) = (hatProd z N).coeff i := by
    intro i hi
    conv_rhs => rw [← hatProd_reflect]
    rw [coeff_reflect, revAt_le hi]
  have e : hatProd z N * (C (1 / 2) * (1 - X ^ 2)) =
      C (1 / 2) * (hatProd z N - hatProd z N * X ^ 2) := by ring
  rw [e, coeff_C_mul, coeff_sub, coeff_mul_X_pow']
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [hatProd, coeff_one]
  · rw [ite_eq_left (by omega), ← h (N + 1) (by omega), show 2 * N - (N + 1) = N + 1 - 2 by omega]
    simp

/-- The coefficients of a product of linear factors in the monic harmonics of dimension `2 m + 3`. -/
theorem monicCoeff_linProd {m : ℕ} (hm : 1 ≤ m) (z : ℕ → ℝ) (N : ℕ) : ∀ J : ℕ,
    monicCoeff (2 * m + 3) J (linProd z N) =
      if J ≤ N then (hatProd z N * kernelW m J).coeff (N - J) else 0 := by
  induction N with
  | zero =>
    intro J
    have h1 : linProd z 0 = monicHarmonic (2 * m + 3) 0 := by simp [linProd, monicHarmonic]
    rw [h1, monicCoeff_self]
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · have h2 : (expand ℝ 2 (kerPoly m 0)).coeff 0 = 1 := by
        have h3 := kerPoly_coeff hm 0 0
        rw [coeff_zero_eq_eval_zero] at h3 ⊢
        rw [expand_eval, zero_pow (by norm_num), h3]
        simp [kerCoeff, betaRatio_zero]
      simp [hatProd, kernelW, mul_coeff_zero, h2]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | succ N ih =>
    intro J
    have h1 : hatProd z (N + 1) = hatProd z N * (C (1 / 2) * (1 + X ^ 2) - C (z N) * X) := by
      rw [hatProd, Finset.prod_range_succ]; rfl
    have h2 : linProd z (N + 1) = X * linProd z N - C (z N) * linProd z N := by
      rw [linProd, Finset.prod_range_succ, ← linProd]; ring
    rw [h1, h2, map_sub, monicCoeff_C_mul]
    cases J with
    | zero =>
      rw [monicCoeff_X_mul_zero, ih, ih, ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _),
        Nat.sub_zero, Nat.sub_zero]
      have e : hatProd z N * (C (1 / 2) * (1 + X ^ 2) - C (z N) * X) * kernelW m 0 =
          hatProd z N * (C (1 / 2) * (1 - X ^ 2))
          + C (recCoeff (2 * m + 3) 0) * (hatProd z N * kernelW m 1 * X ^ 2)
          - C (z N) * (hatProd z N * kernelW m 0 * X) := by
        linear_combination hatProd z N * kernelW_rec_zero hm
      rw [e, coeff_sub, coeff_add, hatProd_symm, coeff_C_mul, coeff_C_mul, coeff_mul_X,
        coeff_mul_X_pow', zero_add]
      congr 2
      by_cases h : 1 ≤ N
      · rw [ite_eq_left h, ite_eq_left (by omega)]; rfl
      · rw [ite_eq_right h, ite_eq_right (by omega)]
    | succ J =>
      rw [monicCoeff_X_mul_succ, ih, ih, ih]
      by_cases h0 : J ≤ N
      · rw [ite_eq_left h0, ite_eq_left (by omega : J + 1 ≤ N + 1), show N + 1 - (J + 1) = N - J by omega]
        have e : hatProd z N * (C (1 / 2) * (1 + X ^ 2) - C (z N) * X) * kernelW m (J + 1) =
            hatProd z N * kernelW m J
            + C (recCoeff (2 * m + 3) (J + 1)) * (hatProd z N * kernelW m (J + 2) * X ^ 2)
            - C (z N) * (hatProd z N * kernelW m (J + 1) * X) := by
          linear_combination hatProd z N * kernelW_rec hm J
        rw [e, coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow']
        congr 2
        · congr 1
          by_cases h : J + 2 ≤ N
          · rw [ite_eq_left h, ite_eq_left (by omega), show N - J - 2 = N - (J + 2) by omega]
          · rw [ite_eq_right h, ite_eq_right (by omega)]
        · by_cases h : J + 1 ≤ N
          · rw [ite_eq_left h, show N - J = (N - (J + 1)) + 1 by omega, coeff_mul_X]
          · rw [ite_eq_right h, show N - J = 0 by omega]; simp
      · rw [ite_eq_right h0, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        simp

end SharpCriticalDimensionsStringResidues
