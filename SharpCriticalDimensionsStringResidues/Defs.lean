/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.EReal.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The lowest spin fails first: the definitions

The definitions of `Challenge.lean`, repeated word for word.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial Filter Topology Asymptotics

/-! ## 1. Expansions in Gegenbauer polynomials -/

/-- The Gegenbauer polynomial `C_J^{(lam)}(x)`, by its three-term recurrence
`J C_J = 2 (J - 1 + lam) x C_{J-1} - (J - 2 + 2 lam) C_{J-2}`, with `C_0 = 1`, `C_1 = 2 lam x`. For
`lam > 0` these are the coefficients of the generating function `(1 - 2 x z + z²)^(-lam)`, by the
theorem `gegenbauer_generating_function`. -/
def gegenbauer (lam : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C (2 * lam) * X
  | J + 2 => C (1 / ((J : ℝ) + 2)) *
      (C (2 * ((J : ℝ) + 1 + lam)) * X * gegenbauer lam (J + 1)
        - C ((J : ℝ) + 2 * lam) * gegenbauer lam J)

/-- The finite sum `∑_J b_J C_J^{(lam)}`. -/
def gegenbauerSum (lam : ℝ) (b : ℕ →₀ ℝ) : ℝ[X] :=
  b.sum fun J c => C c * gegenbauer lam J

/-- The coefficients `b_J` in `f = ∑_J b_J C_J^{(lam)}`. For `lam > 0` the expansion exists and is
unique, by the theorem `gegenbauer_expansion`, so the choice made here has only one possible
outcome. -/
def gegenbauerCoeff (lam : ℝ) (f : ℝ[X]) : ℕ →₀ ℝ :=
  Classical.epsilon fun b : ℕ →₀ ℝ => f = gegenbauerSum lam b

/-- The coefficient `b_J(f; D)` of spin `J` in dimension `D`: the coefficient of `C_J^{(lam)}` in `f`
for `lam = (D - 3) / 2`. The dimension is a real number, and the definition is meant for `D > 3`. -/
def spinCoeff (D : ℝ) (f : ℝ[X]) (J : ℕ) : ℝ := gegenbauerCoeff ((D - 3) / 2) f J

/-! ## 2. The three families of residues

The level is `n ≥ 1` and the variable `X` is the cosine `x` of the scattering angle. -/

/-- `t = n (x - 1) / 2`. -/
def tVar (n : ℕ) : ℝ[X] := C ((n : ℝ) / 2) * (X - 1)

/-- `u = -n (x + 1) / 2`, so that `t + u = -n`. -/
def uVar (n : ℕ) : ℝ[X] := -(C ((n : ℝ) / 2) * (X + 1))

/-- The superstring residue `P_n = ∏_{j=1}^{n-1} (t + j)`, with `P_1 = 1`. -/
def polyP (n : ℕ) : ℝ[X] := ∏ j ∈ Finset.Icc 1 (n - 1), (tVar n + C (j : ℝ))

/-- The heterotic Cartan-scalar residue
`R_n = -(t u / (n + 1) + n u / (t + 1) + n t / (u + 1)) P_n²`. The two quotients are divisions of
polynomials. For `n ≥ 1` they are exact, by the theorem `residue_polynomials`. -/
def polyR (n : ℕ) : ℝ[X] :=
  -(C (1 / ((n : ℝ) + 1)) * (tVar n * uVar n * polyP n ^ 2)
    + C (n : ℝ) * uVar n * polyP n ^ 2 / (tVar n + 1)
    + C (n : ℝ) * tVar n * polyP n ^ 2 / (uVar n + 1))

/-- `S_n = (x² + 3) R_n`. -/
def polyS (n : ℕ) : ℝ[X] := (X ^ 2 + 3) * polyR n

/-- The three families. -/
inductive Family : Type
  /-- The superstring residues `P_n`. -/
  | P
  /-- The heterotic Cartan-scalar residues `R_n`. -/
  | R
  /-- The heterotic Cartan-scalar residues `S_n = (x² + 3) R_n`. -/
  | S

/-- The member `f_n` of a family at level `n`. -/
def residuePoly : Family → ℕ → ℝ[X]
  | .P => polyP
  | .R => polyR
  | .S => polyS

/-- The number `k(f)`: `k(P) = 1` and `k(R) = k(S) = 2`. -/
def rate : Family → ℝ
  | .P => 1
  | .R => 2
  | .S => 2

/-- The allowed indices `J` at level `n ≥ 1`. For `P_n` they are the `J ≤ n - 1` with
`J = n - 1` modulo 2, for `R_n` the even `J ≤ 2 n`, and for `S_n` the even `J ≤ 2 n + 2`. -/
def IsAllowed : Family → ℕ → ℕ → Prop
  | .P, n, J => J ≤ n - 1 ∧ J % 2 = (n - 1) % 2
  | .R, n, J => J ≤ 2 * n ∧ J % 2 = 0
  | .S, n, J => J ≤ 2 * n + 2 ∧ J % 2 = 0

/-- The lowest allowed index `e(f_n)` at level `n ≥ 1`: for `P_n` it is `0` if `n` is odd and `1` if
`n` is even, and for `R_n` and `S_n` it is `0`. -/
def lowestIndex : Family → ℕ → ℕ
  | .P, n => (n - 1) % 2
  | .R, _ => 0
  | .S, _ => 0

/-! ## 3. Positivity, the critical dimension and the first level of the positive tail -/

/-- `f_n` is positive in dimension `D`: every allowed coefficient is strictly positive. -/
def IsPositiveIn (f : Family) (n : ℕ) (D : ℝ) : Prop :=
  ∀ J : ℕ, IsAllowed f n J → 0 < spinCoeff D (residuePoly f n) J

/-- The critical dimension `D_f(n) = sup ({3} ∪ {D > 3 : f_n is positive in D})`, a number in
`[3, ∞]`. The supremum is taken in the extended real numbers. -/
def criticalDimension (f : Family) (n : ℕ) : EReal :=
  ⨆ (D : ℝ) (_ : D = 3 ∨ (3 < D ∧ IsPositiveIn f n D)), (D : EReal)

/-- The number `N_f(D)`: the least integer `N ≥ 1` such that `f_n` is positive in `D` for every
`n ≥ N`. The infimum is taken in the extended natural numbers, so it is `∞` if there is no such
`N`. -/
def positivityLevel (f : Family) (D : ℝ) : ℕ∞ :=
  ⨅ (N : ℕ) (_ : 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → IsPositiveIn f n D), (N : ℕ∞)

end SharpCriticalDimensionsStringResidues
