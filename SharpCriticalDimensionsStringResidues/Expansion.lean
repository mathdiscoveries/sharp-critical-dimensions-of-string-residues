/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.Defs
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Expansions in Gegenbauer polynomials

For a real index `lam > 0` the polynomial `C_J^{(lam)}` has degree `J` and a positive leading
coefficient, so these polynomials form a basis of the real polynomials. Hence expansions exist and
are unique, and `spinCoeff D` is linear for `D > 3`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial

theorem gegenbauer_natDegree_le_and_coeff_pos {lam : ℝ} (h : 0 < lam) (J : ℕ) :
    (gegenbauer lam J).natDegree ≤ J ∧ 0 < (gegenbauer lam J).coeff J := by
  induction J using Nat.strong_induction_on with
  | _ J ih =>
    match J with
    | 0 => simp [gegenbauer]
    | 1 =>
      constructor
      · simp only [gegenbauer]
        exact (natDegree_C_mul_le _ _).trans natDegree_X_le
      · simp only [gegenbauer, coeff_C_mul, coeff_X_one]
        linarith
    | J + 2 =>
      obtain ⟨d1, c1⟩ := ih (J + 1) (by omega)
      obtain ⟨d0, -⟩ := ih J (by omega)
      have e : gegenbauer lam (J + 2) = C (1 / ((J : ℝ) + 2)) *
          (C (2 * ((J : ℝ) + 1 + lam)) * (X * gegenbauer lam (J + 1))
            - C ((J : ℝ) + 2 * lam) * gegenbauer lam J) := by
        rw [gegenbauer]; ring
      constructor
      · rw [e]
        refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
        · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
          have := natDegree_X_le (R := ℝ)
          omega
        · exact (natDegree_C_mul_le _ _).trans (by omega)
      · rw [e, coeff_C_mul, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul,
          coeff_eq_zero_of_natDegree_lt (show (gegenbauer lam J).natDegree < J + 2 by omega)]
        have : (0 : ℝ) ≤ J := Nat.cast_nonneg J
        rw [mul_zero, sub_zero]
        positivity

theorem gegenbauer_degree {lam : ℝ} (h : 0 < lam) (J : ℕ) : (gegenbauer lam J).degree = J := by
  obtain ⟨h1, h2⟩ := gegenbauer_natDegree_le_and_coeff_pos h J
  exact le_antisymm (natDegree_le_iff_degree_le.mp h1) (le_degree_of_ne_zero h2.ne')

/-- The Gegenbauer polynomials of a positive index as a polynomial sequence. -/
def gegenbauerSequence (lam : ℝ) (h : 0 < lam) : Polynomial.Sequence ℝ where
  elems' := gegenbauer lam
  degree_eq' := gegenbauer_degree h

theorem gegenbauerSequence_isUnit (lam : ℝ) (h : 0 < lam) (J : ℕ) :
    IsUnit (gegenbauerSequence lam h J).leadingCoeff := by
  rw [isUnit_iff_ne_zero, Ne, leadingCoeff_eq_zero, ← degree_eq_bot]
  have : (gegenbauerSequence lam h J).degree = J := gegenbauer_degree h J
  rw [this]
  exact WithBot.coe_ne_bot

/-- The Gegenbauer polynomials of a positive index as a basis of the real polynomials. -/
def gegenbauerBasis (lam : ℝ) (h : 0 < lam) : Module.Basis ℕ ℝ ℝ[X] :=
  (gegenbauerSequence lam h).basis (gegenbauerSequence_isUnit lam h)

theorem gegenbauerBasis_apply (lam : ℝ) (h : 0 < lam) (J : ℕ) :
    gegenbauerBasis lam h J = gegenbauer lam J := by
  simp only [gegenbauerBasis, Polynomial.Sequence.basis_eq_self]
  rfl

theorem gegenbauerSum_eq (lam : ℝ) (h : 0 < lam) (b : ℕ →₀ ℝ) :
    gegenbauerSum lam b = (gegenbauerBasis lam h).repr.symm b := by
  rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply, gegenbauerSum]
  refine Finsupp.sum_congr fun J _ => ?_
  rw [gegenbauerBasis_apply, smul_eq_C_mul]

theorem eq_gegenbauerSum_iff (lam : ℝ) (h : 0 < lam) (f : ℝ[X]) (b : ℕ →₀ ℝ) :
    f = gegenbauerSum lam b ↔ b = (gegenbauerBasis lam h).repr f := by
  rw [gegenbauerSum_eq lam h, LinearEquiv.eq_symm_apply, eq_comm]

theorem gegenbauerCoeff_eq_repr (lam : ℝ) (h : 0 < lam) (f : ℝ[X]) :
    gegenbauerCoeff lam f = (gegenbauerBasis lam h).repr f := by
  have h' : ∃ b : ℕ →₀ ℝ, f = gegenbauerSum lam b := ⟨_, (eq_gegenbauerSum_iff lam h f _).2 rfl⟩
  exact (eq_gegenbauerSum_iff lam h f _).1 (Classical.epsilon_spec h')

/-- For `lam > 0` every real polynomial has exactly one expansion in the Gegenbauer polynomials
`C_J^{(lam)}`, and `gegenbauerCoeff` gives its coefficients. -/
theorem gegenbauer_expansion (lam : ℝ) (hlam : 0 < lam) (f : ℝ[X]) :
    (∃! b : ℕ →₀ ℝ, f = gegenbauerSum lam b) ∧ f = gegenbauerSum lam (gegenbauerCoeff lam f) :=
  ⟨⟨_, (eq_gegenbauerSum_iff lam hlam f _).2 rfl,
    fun b hb => (eq_gegenbauerSum_iff lam hlam f b).1 hb⟩,
    (eq_gegenbauerSum_iff lam hlam f _).2 (gegenbauerCoeff_eq_repr lam hlam f)⟩

theorem spinCoeff_eq_repr {D : ℝ} (hD : 3 < D) (f : ℝ[X]) (J : ℕ) :
    spinCoeff D f J =
      (gegenbauerBasis ((D - 3) / 2) (by linarith : 0 < (D - 3) / 2)).repr f J := by
  rw [spinCoeff, gegenbauerCoeff_eq_repr]

theorem spinCoeff_add {D : ℝ} (hD : 3 < D) (f g : ℝ[X]) (J : ℕ) :
    spinCoeff D (f + g) J = spinCoeff D f J + spinCoeff D g J := by
  simp [spinCoeff_eq_repr hD]

theorem spinCoeff_C_mul {D : ℝ} (hD : 3 < D) (a : ℝ) (f : ℝ[X]) (J : ℕ) :
    spinCoeff D (C a * f) J = a * spinCoeff D f J := by
  simp [spinCoeff_eq_repr hD, ← smul_eq_C_mul]

theorem spinCoeff_gegenbauer {D : ℝ} (hD : 3 < D) (K J : ℕ) :
    spinCoeff D (gegenbauer ((D - 3) / 2) K) J = if K = J then 1 else 0 := by
  rw [spinCoeff_eq_repr hD, ← gegenbauerBasis_apply _ (by linarith : 0 < (D - 3) / 2),
    Module.Basis.repr_self, Finsupp.single_apply]

end SharpCriticalDimensionsStringResidues
