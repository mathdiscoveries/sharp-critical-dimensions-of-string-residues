/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.Expansion
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-!
# Monic Gegenbauer polynomials

The Gegenbauer polynomials of index `(D - 3) / 2`, scaled to be monic, satisfy
`x m_j = m_{j+1} + b_j m_{j-1}` for `j ≥ 1`. The recurrence and the basis are defined for every real `d`. For
`D > 3` the coefficients of a polynomial in this basis are positive multiples of the coefficients
`spinCoeff`, so signs can be read off here.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial

/-- The recurrence coefficient `b_{j+1}` of the monic harmonics in dimension `d`. -/
def recCoeff (d : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 / (d - 1)
  else ((j : ℝ) + 1) * ((j : ℝ) + d - 3) / ((2 * (j : ℝ) + d - 3) * (2 * (j : ℝ) + d - 1))

theorem recCoeff_zero (d : ℝ) : recCoeff d 0 = 1 / (d - 1) := by simp [recCoeff]

theorem recCoeff_succ (d : ℝ) (j : ℕ) : recCoeff d (j + 1) =
    ((j : ℝ) + 2) * ((j : ℝ) + d - 2) / ((2 * (j : ℝ) + d - 1) * (2 * (j : ℝ) + d + 1)) := by
  rw [recCoeff, ite_eq_right (Nat.succ_ne_zero j)]
  push_cast
  congr 1 <;> ring

theorem recCoeff_pos {d : ℝ} (hd : 3 ≤ d) (j : ℕ) : 0 < recCoeff d j := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  cases j with
  | zero => rw [recCoeff_zero]; exact one_div_pos.2 (by linarith)
  | succ j =>
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [recCoeff_succ]
    exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

/-- The monic harmonic `m_j` in dimension `d`. -/
def monicHarmonic (d : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | j + 2 => X * monicHarmonic d (j + 1) - C (recCoeff d j) * monicHarmonic d j

theorem X_mul_monicHarmonic_zero (d : ℝ) : X * monicHarmonic d 0 = monicHarmonic d 1 := by
  simp [monicHarmonic]

theorem X_mul_monicHarmonic_succ (d : ℝ) (j : ℕ) : X * monicHarmonic d (j + 1) =
    monicHarmonic d (j + 2) + C (recCoeff d j) * monicHarmonic d j := by
  rw [monicHarmonic]; ring

theorem monicHarmonic_monic (d : ℝ) (j : ℕ) :
    (monicHarmonic d j).Monic ∧ (monicHarmonic d j).natDegree = j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simp [monicHarmonic]
    | 1 => simp [monicHarmonic, monic_X]
    | j + 2 =>
      obtain ⟨m1, d1⟩ := ih (j + 1) (by omega)
      obtain ⟨m0, d0⟩ := ih j (by omega)
      have m2 : (X * monicHarmonic d (j + 1)).Monic := monic_X.mul m1
      have d2 : (X * monicHarmonic d (j + 1)).natDegree = j + 2 := by
        rw [monic_X.natDegree_mul m1, d1, natDegree_X]; omega
      have hlt : (C (recCoeff d j) * monicHarmonic d j).degree <
          (X * monicHarmonic d (j + 1)).degree := by
        rw [degree_eq_natDegree m2.ne_zero, d2]
        refine lt_of_le_of_lt degree_le_natDegree ?_
        have := natDegree_C_mul_le (recCoeff d j) (monicHarmonic d j)
        exact_mod_cast (show _ < j + 2 by omega)
      rw [monicHarmonic]
      refine ⟨m2.sub_of_left hlt, ?_⟩
      rw [natDegree_sub_eq_left_of_natDegree_lt, d2]
      rw [d2]
      exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by omega)

/-- The monic harmonics as a polynomial sequence. -/
def monicSequence (d : ℝ) : Polynomial.Sequence ℝ where
  elems' := monicHarmonic d
  degree_eq' j := by
    obtain ⟨m, h⟩ := monicHarmonic_monic d j
    rw [degree_eq_natDegree m.ne_zero, h]

theorem monicSequence_isUnit (d : ℝ) (j : ℕ) : IsUnit (monicSequence d j).leadingCoeff := by
  have : (monicSequence d j).leadingCoeff = 1 := (monicHarmonic_monic d j).1
  rw [this]
  exact isUnit_one

/-- The monic harmonics as a basis of the real polynomials. -/
def monicBasis (d : ℝ) : Module.Basis ℕ ℝ ℝ[X] :=
  (monicSequence d).basis (monicSequence_isUnit d)

theorem monicBasis_apply (d : ℝ) (j : ℕ) : monicBasis d j = monicHarmonic d j := by
  simp only [monicBasis, Polynomial.Sequence.basis_eq_self]
  rfl

/-- The coefficient of `m_j` in the expansion of `p` in the monic harmonics, as a linear form. -/
def monicCoeff (d : ℝ) (j : ℕ) : ℝ[X] →ₗ[ℝ] ℝ := (monicBasis d).coord j

theorem monicCoeff_self (d : ℝ) (i j : ℕ) :
    monicCoeff d j (monicHarmonic d i) = if i = j then 1 else 0 := by
  rw [monicCoeff, Module.Basis.coord_apply, ← monicBasis_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

theorem monicCoeff_C_mul (d : ℝ) (j : ℕ) (a : ℝ) (p : ℝ[X]) :
    monicCoeff d j (C a * p) = a * monicCoeff d j p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- Two linear forms agree if they agree on the monic harmonics. -/
theorem linearMap_ext_monic (d : ℝ) {f g : ℝ[X] →ₗ[ℝ] ℝ}
    (h : ∀ i, f (monicHarmonic d i) = g (monicHarmonic d i)) : f = g :=
  (monicBasis d).ext fun i => by rw [monicBasis_apply, h]

/-- Multiplication by `x`, spin 0. This is (F1) of the written proof in the monic normalisation. -/
theorem monicCoeff_X_mul_zero (d : ℝ) (p : ℝ[X]) :
    monicCoeff d 0 (X * p) = recCoeff d 0 * monicCoeff d 1 p := by
  have := linearMap_ext_monic d (f := (monicCoeff d 0).comp (LinearMap.mulLeft ℝ (X : ℝ[X])))
    (g := recCoeff d 0 • monicCoeff d 1) fun i => by
      cases i with
      | zero => simp [X_mul_monicHarmonic_zero, monicCoeff_self]
      | succ i =>
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, X_mul_monicHarmonic_succ,
          map_add, monicCoeff_C_mul, monicCoeff_self, LinearMap.smul_apply, smul_eq_mul]
        rcases i with _ | i <;> simp
  exact congrArg (fun f => f p) this

/-- Multiplication by `x`, positive spin. This is (F1) of the written proof in the monic normalisation. -/
theorem monicCoeff_X_mul_succ (d : ℝ) (j : ℕ) (p : ℝ[X]) :
    monicCoeff d (j + 1) (X * p) =
      monicCoeff d j p + recCoeff d (j + 1) * monicCoeff d (j + 2) p := by
  have := linearMap_ext_monic d
    (f := (monicCoeff d (j + 1)).comp (LinearMap.mulLeft ℝ (X : ℝ[X])))
    (g := monicCoeff d j + recCoeff d (j + 1) • monicCoeff d (j + 2)) fun i => by
      cases i with
      | zero =>
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, X_mul_monicHarmonic_zero,
          LinearMap.add_apply, LinearMap.smul_apply, monicCoeff_self, smul_eq_mul]
        rcases j with _ | j <;> simp
      | succ i =>
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, X_mul_monicHarmonic_succ,
          map_add, monicCoeff_C_mul, monicCoeff_self, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, Nat.add_right_cancel_iff]
        have e1 : (i + 2 = j + 1) = (i + 1 = j) := by rw [eq_iff_iff]; omega
        simp only [e1]
        by_cases h : i = j + 1 <;> simp [h]
  exact congrArg (fun f => f p) this

/-! ### The Gegenbauer polynomials are positive multiples of the monic ones -/

/-- The factor between `C_j^{((D-3)/2)}` and the monic harmonic `m_j` in dimension `D`. -/
def waveScale (D : ℝ) (j : ℕ) : ℝ := ∏ i ∈ Finset.range j, ((2 * (i : ℝ) + D - 3) / ((i : ℝ) + 1))

theorem waveScale_succ (D : ℝ) (j : ℕ) :
    waveScale D (j + 1) = waveScale D j * ((2 * (j : ℝ) + D - 3) / ((j : ℝ) + 1)) :=
  Finset.prod_range_succ _ _

theorem waveScale_pos {D : ℝ} (hD : 3 < D) (j : ℕ) : 0 < waveScale D j :=
  Finset.prod_pos fun a _ => by
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    exact div_pos (by linarith) (by linarith)

theorem gegenbauer_eq_monic {D : ℝ} (hD : 3 < D) (j : ℕ) :
    gegenbauer ((D - 3) / 2) j = C (waveScale D j) * monicHarmonic D j := by
  let g : ℕ → ℝ := waveScale D
  have gs : ∀ i, g (i + 1) = g i * ((2 * (i : ℝ) + D - 3) / ((i : ℝ) + 1)) := waveScale_succ D
  change _ = C (g j) * _
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simp [g, waveScale, gegenbauer, monicHarmonic]
    | 1 =>
      have : g 1 = (D : ℝ) - 3 := by rw [gs]; simp [g, waveScale]
      rw [this, gegenbauer, monicHarmonic]
      congr 2; ring
    | j + 2 =>
      rw [gegenbauer, ih (j + 1) (by omega), ih j (by omega), monicHarmonic, gs (j + 1), gs j]
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      refine Polynomial.funext fun x => ?_
      simp only [eval_mul, eval_sub, eval_C, eval_X]
      rcases j with _ | j
      · have : g 0 = 1 := by simp [g, waveScale]
        rw [recCoeff_zero, this]
        have h1 : (D : ℝ) - 1 ≠ 0 := by linarith
        push_cast
        field_simp
        ring
      · rw [recCoeff_succ]
        push_cast at hj ⊢
        have h1 : 2 * (j : ℝ) + D - 1 ≠ 0 := by linarith
        have h2 : 2 * (j : ℝ) + D + 1 ≠ 0 := by linarith
        have h5 : (j : ℝ) + 2 ≠ 0 := by linarith
        have h6 : (j : ℝ) + 3 ≠ 0 := by linarith
        have hB : ((j : ℝ) + D - 2) / ((j : ℝ) + 3) = (2 * (j : ℝ) + D - 1) / ((j : ℝ) + 2) *
            ((2 * (j : ℝ) + D + 1) / ((j : ℝ) + 3)) * (((j : ℝ) + 2) * ((j : ℝ) + D - 2) /
              ((2 * (j : ℝ) + D - 1) * (2 * (j : ℝ) + D + 1))) := by
          rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff h6
            (mul_ne_zero (mul_ne_zero h5 h6) (mul_ne_zero h1 h2))]
          ring
        rw [show 2 * ((j : ℝ) + 1) + D - 3 = 2 * (j : ℝ) + D - 1 by ring,
          show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring, show (j : ℝ) + 1 + 2 = (j : ℝ) + 3 by ring,
          show 2 * ((j : ℝ) + 2) + D - 3 = 2 * (j : ℝ) + D + 1 by ring,
          show (j : ℝ) + 2 + 1 = (j : ℝ) + 3 by ring]
        linear_combination (-(g (j + 1) * eval x (monicHarmonic D (j + 1)))) * hB

/-- The monic coefficient is a fixed positive multiple of `spinCoeff`. -/
theorem monicCoeff_eq {D : ℝ} (hD : 3 < D) (p : ℝ[X]) (j : ℕ) :
    monicCoeff D j p = waveScale D j * spinCoeff D p j := by
  have hl : 0 < (D - 3) / 2 := by linarith
  have := (gegenbauerBasis _ hl).ext (f₁ := monicCoeff D j)
    (f₂ := waveScale D j • (gegenbauerBasis _ hl).coord j) fun i => by
      rw [LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
        gegenbauerBasis_apply, gegenbauer_eq_monic hD, monicCoeff_C_mul, monicCoeff_self,
        Finsupp.single_apply]
      by_cases h : i = j <;> simp [h]
  rw [this, LinearMap.smul_apply, Module.Basis.coord_apply, spinCoeff_eq_repr hD, smul_eq_mul]

theorem spinCoeff_pos_iff {D : ℝ} (hD : 3 < D) (p : ℝ[X]) (j : ℕ) :
    0 < spinCoeff D p j ↔ 0 < monicCoeff D j p := by
  rw [monicCoeff_eq hD, mul_pos_iff_of_pos_left (waveScale_pos hD j)]

theorem spinCoeff_nonneg_iff {D : ℝ} (hD : 3 < D) (p : ℝ[X]) (j : ℕ) :
    0 ≤ spinCoeff D p j ↔ 0 ≤ monicCoeff D j p := by
  rw [monicCoeff_eq hD, mul_nonneg_iff_of_pos_left (waveScale_pos hD j)]

theorem spinCoeff_neg_iff {D : ℝ} (hD : 3 < D) (p : ℝ[X]) (j : ℕ) :
    spinCoeff D p j < 0 ↔ monicCoeff D j p < 0 := by
  rw [← not_le, ← not_le, spinCoeff_nonneg_iff hD]

theorem spinCoeff_eq_zero_iff {D : ℝ} (hD : 3 < D) (p : ℝ[X]) (j : ℕ) :
    spinCoeff D p j = 0 ↔ monicCoeff D j p = 0 := by
  rw [monicCoeff_eq hD, mul_eq_zero, or_iff_right (waveScale_pos hD j).ne']

end SharpCriticalDimensionsStringResidues
