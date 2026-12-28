/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.KernelFormula
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The recursion of the generating polynomial

For real `β` the polynomial `ω^N ∏ ((ω + 1/ω)/2 - z_r) (1 - ω²) (1 - β ω²)^M` has a logarithmic derivative
with explicit coefficients: power sums of Chebyshev polynomials at the zeros, and powers of `β`. Its
coefficients therefore satisfy a linear recursion.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open PowerSeries

/-- `ω G' = E G` for formal power series. -/
def IsLogDer (G E : ℝ⟦X⟧) : Prop := X * derivative (R := ℝ) G = E * G

theorem IsLogDer.mul {G₁ E₁ G₂ E₂ : ℝ⟦X⟧} (h₁ : IsLogDer G₁ E₁) (h₂ : IsLogDer G₂ E₂) :
    IsLogDer (G₁ * G₂) (E₁ + E₂) := by
  unfold IsLogDer at *
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination G₂ * h₁ + G₁ * h₂

theorem isLogDer_one : IsLogDer 1 0 := by simp [IsLogDer]

theorem IsLogDer.prod {G E : ℕ → ℝ⟦X⟧} (h : ∀ r, IsLogDer (G r) (E r)) (N : ℕ) :
    IsLogDer (∏ r ∈ Finset.range N, G r) (∑ r ∈ Finset.range N, E r) := by
  induction N with
  | zero => simpa using isLogDer_one
  | succ N ih => rw [Finset.prod_range_succ, Finset.sum_range_succ]; exact ih.mul (h N)

theorem IsLogDer.pow {G E : ℝ⟦X⟧} (h : IsLogDer G E) (M : ℕ) : IsLogDer (G ^ M) (M * E) := by
  have := IsLogDer.prod (G := fun _ => G) (E := fun _ => E) (fun _ => h) M
  simpa using this

/-- The value of the Chebyshev polynomial `T_i` at `z`. -/
def chebT (z : ℝ) (i : ℕ) : ℝ := (Polynomial.Chebyshev.T ℝ i).eval z

theorem chebT_zero (z : ℝ) : chebT z 0 = 1 := by simp [chebT]
theorem chebT_one (z : ℝ) : chebT z 1 = z := by simp [chebT]
theorem chebT_add_two (z : ℝ) (i : ℕ) : chebT z (i + 2) = 2 * z * chebT z (i + 1) - chebT z i := by
  have := Polynomial.Chebyshev.T_add_two ℝ (i : ℤ)
  rw [chebT, chebT, chebT]
  push_cast
  rw [this]
  simp

/-- The logarithmic derivative of one factor `ω ((ω + 1/ω)/2 - z)`. -/
theorem isLogDer_factor (z : ℝ) :
    IsLogDer (((Polynomial.C (1 / 2) * (1 + Polynomial.X ^ 2) - Polynomial.C z * Polynomial.X :
      Polynomial ℝ)) : ℝ⟦X⟧) (mk fun i => if i = 0 then 0 else -2 * chebT z i) := by
  unfold IsLogDer
  have hder : derivative (R := ℝ) (((Polynomial.C (1 / 2) * (1 + Polynomial.X ^ 2)
      - Polynomial.C z * Polynomial.X : Polynomial ℝ)) : ℝ⟦X⟧) = X - C z := by
    rw [derivative_coe]
    have : Polynomial.derivative (Polynomial.C (1 / 2) * (1 + Polynomial.X ^ 2)
      - Polynomial.C z * Polynomial.X : Polynomial ℝ) = Polynomial.X - Polynomial.C z := by
      simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_add,
        Polynomial.derivative_one, Polynomial.derivative_X_pow, Polynomial.derivative_X, zero_add, mul_one]
      norm_num
      rw [← mul_assoc, ← Polynomial.C_mul]
      norm_num
    rw [this]; simp
  rw [hder]
  have e : (((Polynomial.C (1 / 2) * (1 + Polynomial.X ^ 2)
      - Polynomial.C z * Polynomial.X : Polynomial ℝ)) : ℝ⟦X⟧) = C (1 / 2) * (1 + X ^ 2) - C z * X := by
    simp
  rw [e]
  set S : ℝ⟦X⟧ := mk fun i => if i = 0 then 0 else -2 * chebT z i with hS
  have e2 : S * (C (1 / 2) * (1 + X ^ 2) - C z * X) =
      C (1 / 2) * S + C (1 / 2) * (S * X ^ 2) - C z * (S * X) := by ring
  rw [e2]
  ext i
  rw [map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul]
  rcases i with _ | _ | i
  · rw [coeff_mul_X_pow', show S * X = X * S by ring]
    simp [hS]
  · rw [coeff_mul_X_pow', coeff_succ_mul_X, coeff_succ_X_mul]
    simp [hS, chebT_one]
  · rw [coeff_mul_X_pow', coeff_succ_mul_X, coeff_succ_X_mul]
    rcases i with _ | i
    · simp [hS, coeff_X, chebT_one, chebT_add_two, chebT_zero]; ring
    · simp [hS, coeff_X, chebT_add_two]; ring

/-- The logarithmic derivative of `1 - β ω²`. -/
theorem isLogDer_quad (β : ℝ) : IsLogDer (((1 - Polynomial.C β * Polynomial.X ^ 2 : Polynomial ℝ)) : ℝ⟦X⟧)
    (mk fun i => if i ≠ 0 ∧ Even i then -2 * β ^ (i / 2) else 0) := by
  unfold IsLogDer
  have hder : derivative (R := ℝ) (((1 - Polynomial.C β * Polynomial.X ^ 2 : Polynomial ℝ)) : ℝ⟦X⟧) =
      C (-2 * β) * X := by
    rw [derivative_coe]
    have : Polynomial.derivative (1 - Polynomial.C β * Polynomial.X ^ 2 : Polynomial ℝ) =
        Polynomial.C (-2 * β) * Polynomial.X := by
      simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_one,
        Polynomial.derivative_X_pow]
      rw [Polynomial.C_mul]
      norm_num
      ring
    rw [this]; simp
  rw [hder]
  have e : (((1 - Polynomial.C β * Polynomial.X ^ 2 : Polynomial ℝ)) : ℝ⟦X⟧) = 1 - C β * X ^ 2 := by simp
  rw [e]
  set S : ℝ⟦X⟧ := mk fun i => if i ≠ 0 ∧ Even i then -2 * β ^ (i / 2) else 0 with hS
  have e2 : S * (1 - C β * X ^ 2) = S - C β * (S * X ^ 2) := by ring
  have e3 : X * (C (-2 * β) * X) = C (-2 * β) * (X ^ 2 : ℝ⟦X⟧) := by ring
  rw [e2, e3]
  ext i
  rw [map_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow]
  rcases i with _ | _ | _ | i
  · simp [hS]
  · simp [hS]
  · simp [hS]
  · have h1 : (i + 3) / 2 = (i + 1) / 2 + 1 := by omega
    have h2 : Even (i + 1 + 1 + 1) ↔ Even (i + 1) := by grind
    simp only [hS, coeff_mk]
    by_cases h : Even (i + 1)
    · have h3 : Even (i + 1 + 1 + 1) := h2.2 h
      have h4 : i + 1 + 1 + 1 - 2 = i + 1 := by omega
      rw [h4, ite_eq_right (by omega : ¬ i + 1 + 1 + 1 = 2), ite_eq_left ⟨by omega, h3⟩,
        ite_eq_left (by omega : 2 ≤ i + 1 + 1 + 1), ite_eq_left ⟨by omega, h⟩, show (i + 1 + 1 + 1) / 2 = (i + 1) / 2 + 1 by omega, pow_succ]
      ring
    · have h3 : ¬ Even (i + 1 + 1 + 1) := fun h' => h (h2.1 h')
      have h4 : i + 1 + 1 + 1 - 2 = i + 1 := by omega
      rw [h4, ite_eq_right (by omega : ¬ i + 1 + 1 + 1 = 2), ite_eq_right (fun h' => h3 h'.2),
        ite_eq_left (by omega : 2 ≤ i + 1 + 1 + 1), ite_eq_right (fun h' => h h'.2)]
      ring

/-- The coefficients of a series with a logarithmic derivative satisfy a linear recursion. -/
theorem IsLogDer.coeff_rec {G E : ℝ⟦X⟧} (h : IsLogDer G E) (l : ℕ) :
    (l : ℝ) * coeff l G = ∑ i ∈ Finset.range (l + 1), coeff i E * coeff (l - i) G := by
  have h1 := congrArg (coeff l) h
  rw [coeff_mul l E G, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
  rw [← h1]
  rcases l with _ | l
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

/-- If `E` in `ωG′ = EG` has zero constant term and vanishing odd coefficients, the even coefficients of `G`
satisfy the recursion that `renewal_pos` uses, and the odd ones vanish. -/
theorem IsLogDer.even_rec {G E : ℝ⟦X⟧} (h : IsLogDer G E) (h0 : coeff 0 E = 0)
    (hodd : ∀ i, ¬ Even i → coeff i E = 0) :
    (∀ l, ¬ Even l → coeff l G = 0) ∧ ∀ l : ℕ, (l : ℝ) * coeff (2 * l) G =
      ∑ i ∈ Finset.Icc 1 l, coeff (2 * i) E / 2 * coeff (2 * (l - i)) G := by
  have h1 : ∀ l, ¬ Even l → coeff l G = 0 := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro hl
      have h2 := h.coeff_rec l
      rw [Finset.sum_eq_zero] at h2
      · have : (l : ℝ) ≠ 0 := by
          rintro h3
          have : l = 0 := by exact_mod_cast h3
          exact hl (by simp [this])
        exact (mul_eq_zero.1 h2).resolve_left this
      · intro i hi
        rw [Finset.mem_range] at hi
        by_cases hie : Even i
        · rcases Nat.eq_zero_or_pos i with rfl | hi0
          · rw [h0, zero_mul]
          · rw [ih (l - i) (by omega) (by grind), mul_zero]
        · rw [hodd i hie, zero_mul]
  refine ⟨h1, fun l => ?_⟩
  have h2 := h.coeff_rec (2 * l)
  have h3 : ∑ i ∈ Finset.range (2 * l + 1), coeff i E * coeff (2 * l - i) G =
      ∑ i ∈ Finset.Icc 1 l, coeff (2 * i) E * coeff (2 * (l - i)) G := by
    symm
    refine Finset.sum_of_injOn (fun i => 2 * i) (fun a _ b _ h => by simpa using h) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.coe_Icc, Set.mem_Icc, Finset.coe_range, Set.mem_Iio] at hi ⊢
      omega
    · intro i hi hi'
      rw [Finset.mem_range] at hi
      rcases Nat.even_or_odd i with ⟨r, hr⟩ | ho
      · rcases Nat.eq_zero_or_pos r with rfl | hr0
        · rw [hr, h0, zero_mul]
        · exact absurd ⟨r, by simp only [Finset.coe_Icc, Set.mem_Icc]; omega, by simp only; omega⟩ hi'
      · rw [hodd i (by simpa using ho), zero_mul]
    · intro i _
      rw [Nat.mul_sub]
  rw [h3] at h2
  push_cast at h2
  have h4 : ∑ i ∈ Finset.Icc 1 l, coeff (2 * i) E / 2 * coeff (2 * (l - i)) G =
      (∑ i ∈ Finset.Icc 1 l, coeff (2 * i) E * coeff (2 * (l - i)) G) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h4, ← h2]; ring

end SharpCriticalDimensionsStringResidues
