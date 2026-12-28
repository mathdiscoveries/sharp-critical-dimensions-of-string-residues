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
# The lowest spin fails first: the statements

The level-`n` residues of a superstring amplitude (`P_n`) and of heterotic amplitudes of Cartan
scalars (`R_n` and `S_n = (x² + 3) R_n`) are polynomials in the cosine `x` of the scattering angle. A
residue is positive in dimension `D` if its allowed coefficients in the Gegenbauer polynomials
`C_J^{((D-3)/2)}` are all strictly positive. This file defines these objects and states that for all
large `n` a residue is positive exactly for `3 < D < D_f(n)`, where `D_f(n)` is the first zero of
the coefficient of the lowest allowed spin. It also states the expansion of `D_f(n)` as `n → ∞` and
of `log N_f(D)` as `D → ∞`, where `N_f(D)` is the first level of the positive tail.
The proofs here are placeholders.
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

/-! ## 4. The objects are the intended ones -/

/-- The generating function of the Gegenbauer polynomials: for `lam > 0`, `-1 ≤ x ≤ 1` and
`-1 < z < 1`, the series `∑_J C_J^{(lam)}(x) z^J` converges to `(1 - 2 x z + z²)^(-lam)`. -/
theorem gegenbauer_generating_function (lam : ℝ) (hlam : 0 < lam) (x : ℝ) (hx : |x| ≤ 1) (z : ℝ)
    (hz : |z| < 1) :
    HasSum (fun J : ℕ => (gegenbauer lam J).eval x * z ^ J) ((1 - 2 * x * z + z ^ 2) ^ (-lam)) := by
  sorry

/-- For `lam > 0` every real polynomial has exactly one expansion in the Gegenbauer polynomials
`C_J^{(lam)}`, and `gegenbauerCoeff` gives its coefficients. -/
theorem gegenbauer_expansion (lam : ℝ) (hlam : 0 < lam) (f : ℝ[X]) :
    (∃! b : ℕ →₀ ℝ, f = gegenbauerSum lam b) ∧ f = gegenbauerSum lam (gegenbauerCoeff lam f) := by
  sorry

/-- The residue polynomials at level `n ≥ 1`. `P_n` has degree `n - 1` and parity `(-1)^(n-1)`. The
two quotients in `R_n` are exact, so `R_n(x)` is given by the formula with the apparent poles at every
real `x` with `t ≠ -1` and `u ≠ -1`. `R_n` is even of degree `2 n`, and `S_n` is even of degree
`2 n + 2`. Moreover `P_1 = 1`, `R_1 = (x² + 15) / 8` and `R_2 = (x⁴ + 11 x²) / 3`. -/
theorem residue_polynomials :
    (∀ n : ℕ, 1 ≤ n →
      (polyP n).natDegree = n - 1 ∧
      (∀ x : ℝ, (polyP n).eval (-x) = (-1) ^ (n - 1) * (polyP n).eval x) ∧
      (tVar n + 1 ∣ C (n : ℝ) * uVar n * polyP n ^ 2) ∧
      (uVar n + 1 ∣ C (n : ℝ) * tVar n * polyP n ^ 2) ∧
      (∀ x t u : ℝ, t = n * (x - 1) / 2 → u = -(n * (x + 1) / 2) → t + 1 ≠ 0 → u + 1 ≠ 0 →
        (polyR n).eval x =
          -(t * u / (n + 1) + n * u / (t + 1) + n * t / (u + 1)) * (polyP n).eval x ^ 2) ∧
      (polyR n).natDegree = 2 * n ∧
      (∀ x : ℝ, (polyR n).eval (-x) = (polyR n).eval x) ∧
      (polyS n).natDegree = 2 * n + 2 ∧
      (∀ x : ℝ, (polyS n).eval (-x) = (polyS n).eval x)) ∧
    polyP 1 = 1 ∧ polyR 1 = C (1 / 8) * (X ^ 2 + 15) ∧ polyR 2 = C (1 / 3) * (X ^ 4 + 11 * X ^ 2) := by
  sorry

/-- At every level `n ≥ 1`, `lowestIndex f n` is the lowest allowed index. -/
theorem lowest_allowed_index (f : Family) (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {J : ℕ | IsAllowed f n J} (lowestIndex f n) := by
  sorry

/-! ## 5. The theorem -/

/-- The lowest spin fails first. There are numbers `D_f(n)`, for the three families `f`, with the
following properties. For each `f` and all large `n`: `D_f(n) > 3`; for real `D > 3`, all allowed
coefficients of `f_n` are strictly positive if and only if `D < D_f(n)`; at `D = D_f(n)` the lowest
allowed coefficient is zero and every other allowed coefficient is strictly positive. And, as
`n → ∞`, `D_f(n) = 2 k (log n + γ) + 2 + o(1)`, with `k = 1` for `P_n` and `k = 2` for `R_n` and
`S_n`. -/
theorem lowest_spin_fails_first :
    ∃ Dc : Family → ℕ → ℝ,
      (∀ f : Family, ∀ᶠ n : ℕ in atTop,
        3 < Dc f n ∧
        (∀ D : ℝ, 3 < D →
          ((∀ J : ℕ, IsAllowed f n J → 0 < spinCoeff D (residuePoly f n) J) ↔ D < Dc f n)) ∧
        spinCoeff (Dc f n) (residuePoly f n) (lowestIndex f n) = 0 ∧
        (∀ J : ℕ, IsAllowed f n J → J ≠ lowestIndex f n →
          0 < spinCoeff (Dc f n) (residuePoly f n) J)) ∧
      (∀ f : Family, Tendsto (fun n : ℕ => Dc f n -
        (2 * rate f * (Real.log n + Real.eulerMascheroniConstant) + 2)) atTop (𝓝 0)) := by
  sorry

/-- Part (a). There is one `n₀` for the three families such that for every `n ≥ n₀` the critical
dimension `d = D_f(n)` is a real number with `3 < d ≤ 2 k log n + 6`, where `k = k(f)`. For real
`D > 3`, `f_n` is positive in `D` if and only if `D < d`. At `D = d` the lowest allowed coefficient is
zero and every other allowed coefficient is strictly positive. For `3 < D ≤ 2 k log n + 6` the lowest
allowed coefficient is zero only at `D = d`, and it is negative for `d < D ≤ 2 k log n + 6`. -/
theorem lowest_spin_decides :
    ∃ n₀ : ℕ, ∀ f : Family, ∀ n : ℕ, n₀ ≤ n → ∃ d : ℝ,
      criticalDimension f n = (d : EReal) ∧ 3 < d ∧ d ≤ 2 * rate f * Real.log n + 6 ∧
      (∀ D : ℝ, 3 < D → (IsPositiveIn f n D ↔ D < d)) ∧
      spinCoeff d (residuePoly f n) (lowestIndex f n) = 0 ∧
      (∀ J : ℕ, IsAllowed f n J → J ≠ lowestIndex f n → 0 < spinCoeff d (residuePoly f n) J) ∧
      (∀ D : ℝ, 3 < D → D ≤ 2 * rate f * Real.log n + 6 →
        spinCoeff D (residuePoly f n) (lowestIndex f n) = 0 → D = d) ∧
      (∀ D : ℝ, d < D → D ≤ 2 * rate f * Real.log n + 6 →
        spinCoeff D (residuePoly f n) (lowestIndex f n) < 0) := by
  sorry

/-- Part (b), for each family `f` with `k = k(f)`: as `n → ∞`,
`D_f(n) = 2 k (log n + γ) + 2 + 2 (ζ(2) + ζ(3)) / log n + O(1 / (log n)²)`. The values `ζ(2)` and
`ζ(3)` are real, and `re` only turns them into real numbers. By part (a) the critical dimension is a
real number for all large `n`, and `toReal` gives it as such. -/
theorem critical_dimension_expansion (f : Family) :
    (fun n : ℕ => (criticalDimension f n).toReal -
        (2 * rate f * (Real.log n + Real.eulerMascheroniConstant) + 2
          + 2 * ((riemannZeta 2).re + (riemannZeta 3).re) / Real.log n))
      =O[atTop] fun n : ℕ => 1 / Real.log n ^ 2 := by
  sorry

/-- The two leading terms in part (b): as `n → ∞`, `D_P(n) = 2 log n + 2 + 2 γ + o(1)`, and `D_R(n)`
and `D_S(n)` are both `4 log n + 2 + 4 γ + o(1)`. -/
theorem critical_dimension_leading_terms :
    Tendsto (fun n : ℕ => (criticalDimension .P n).toReal -
      (2 * Real.log n + 2 + 2 * Real.eulerMascheroniConstant)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (criticalDimension .R n).toReal -
      (4 * Real.log n + 2 + 4 * Real.eulerMascheroniConstant)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (criticalDimension .S n).toReal -
      (4 * Real.log n + 2 + 4 * Real.eulerMascheroniConstant)) atTop (𝓝 0) := by
  sorry

/-- Part (c), for each family `f` with `k = k(f)`: `N_f(D)` is finite for every real `D > 3`, and as
the real number `D` tends to infinity,
`log N_f(D) = (D - 2) / (2 k) - γ - 2 (ζ(2) + ζ(3)) / D + O(1 / D²)`. -/
theorem last_exceptional_level (f : Family) :
    (∀ D : ℝ, 3 < D → positivityLevel f D ≠ ⊤) ∧
    (fun D : ℝ => Real.log ((positivityLevel f D).toNat : ℝ) -
        ((D - 2) / (2 * rate f) - Real.eulerMascheroniConstant
          - 2 * ((riemannZeta 2).re + (riemannZeta 3).re) / D))
      =O[atTop] fun D : ℝ => 1 / D ^ 2 := by
  sorry

/-- The consequences stated in part (c): as the real number `D` tends to infinity, the ratios of
`N_P(D)` to `e^(-1-γ) e^(D/2)`, and of `N_R(D)` and `N_S(D)` to `e^(-1/2-γ) e^(D/4)`, tend to 1. -/
theorem last_exceptional_level_equivalents :
    Tendsto (fun D : ℝ => ((positivityLevel .P D).toNat : ℝ) /
      (Real.exp (-1 - Real.eulerMascheroniConstant) * Real.exp (D / 2))) atTop (𝓝 1) ∧
    Tendsto (fun D : ℝ => ((positivityLevel .R D).toNat : ℝ) /
      (Real.exp (-1 / 2 - Real.eulerMascheroniConstant) * Real.exp (D / 4))) atTop (𝓝 1) ∧
    Tendsto (fun D : ℝ => ((positivityLevel .S D).toNat : ℝ) /
      (Real.exp (-1 / 2 - Real.eulerMascheroniConstant) * Real.exp (D / 4))) atTop (𝓝 1) := by
  sorry

/-- Part (d), for each family `f` and every real `D > 3`: only finitely many pairs `(n, J)`, with
`n ≥ 1` and `J` allowed at level `n`, have `b_J(f_n; D) ≤ 0`. They all have `n < N_f(D)`. This bound
is optimal: if `N_f(D) > 1`, there is such a pair with `n = N_f(D) - 1`. -/
theorem finitely_many_failures (f : Family) (D : ℝ) (hD : 3 < D) :
    {q : ℕ × ℕ | 1 ≤ q.1 ∧ IsAllowed f q.1 q.2 ∧
      spinCoeff D (residuePoly f q.1) q.2 ≤ 0}.Finite ∧
    ∃ N : ℕ, positivityLevel f D = (N : ℕ∞) ∧
      (∀ n J : ℕ, 1 ≤ n → IsAllowed f n J → spinCoeff D (residuePoly f n) J ≤ 0 → n < N) ∧
      (1 < N → ∃ J : ℕ, IsAllowed f (N - 1) J ∧ spinCoeff D (residuePoly f (N - 1)) J ≤ 0) := by
  sorry

/-! ## 6. The scale of the last exceptional level, and small levels -/

/-- The scale for the superstring. For all large real `D`, `N_P(D) - 1` is the last level `n ≥ 1` at
which `P_n` has an allowed coefficient that is not positive. As `D → ∞` its ratio to
`e^((D-2)/2 - γ)` tends to 1. It is exponentially larger in `D` than `e^(γ (D-2)/2)`: there is a
constant `c > 0` such that, for all large `D`, it is at least `e^(c D)` times that number. -/
theorem superstring_last_level :
    (∀ᶠ D : ℝ in atTop,
      IsGreatest {n : ℕ | 1 ≤ n ∧ ∃ J : ℕ, IsAllowed .P n J ∧
        spinCoeff D (residuePoly .P n) J ≤ 0} ((positivityLevel .P D).toNat - 1)) ∧
    Tendsto (fun D : ℝ => (((positivityLevel .P D).toNat - 1 : ℕ) : ℝ) /
      Real.exp ((D - 2) / 2 - Real.eulerMascheroniConstant)) atTop (𝓝 1) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℝ in atTop,
      Real.exp (c * D) * Real.exp (Real.eulerMascheroniConstant * (D - 2) / 2) ≤
        (((positivityLevel .P D).toNat - 1 : ℕ) : ℝ) := by
  sorry

/-- Small levels, by an exact computation: `P_n` for `3 ≤ n ≤ 40`, and `R_n` and `S_n` for
`3 ≤ n ≤ 20`. The critical dimension `d` is a real number greater than 3. It is the first zero of the
lowest allowed coefficient, which is strictly positive for `3 < D < d`. At `D = d` every other allowed
coefficient is strictly positive. -/
theorem small_levels (f : Family) (n : ℕ) (h3 : 3 ≤ n) (hn : n ≤ 20 ∨ (f = .P ∧ n ≤ 40)) :
    ∃ d : ℝ, criticalDimension f n = (d : EReal) ∧ 3 < d ∧
      spinCoeff d (residuePoly f n) (lowestIndex f n) = 0 ∧
      (∀ D : ℝ, 3 < D → D < d → 0 < spinCoeff D (residuePoly f n) (lowestIndex f n)) ∧
      (∀ J : ℕ, IsAllowed f n J → J ≠ lowestIndex f n → 0 < spinCoeff d (residuePoly f n) J) := by
  sorry

/-- The critical dimension of `P_3` is 10. -/
theorem critical_dimension_three : criticalDimension .P 3 = 10 := by
  sorry

end SharpCriticalDimensionsStringResidues
