/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.Monic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Monomials and descent

The coefficients of a monomial in the monic Gegenbauer polynomials, and the connection formula (F2)
of the written proof in the monic normalisation: for `3 ≤ d' ≤ d` a monic Gegenbauer polynomial of
dimension `d` is a nonnegative combination of those of dimension `d'`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial

/-- The product `c (c + 2) ⋯ (c + 2 q - 2)`. -/
def evenRising (c : ℝ) (q : ℕ) : ℝ := ∏ i ∈ Finset.range q, (c + 2 * (i : ℝ))

theorem evenRising_zero (c : ℝ) : evenRising c 0 = 1 := by simp [evenRising]

theorem evenRising_succ (c : ℝ) (q : ℕ) :
    evenRising c (q + 1) = evenRising c q * (c + 2 * (q : ℝ)) := Finset.prod_range_succ _ _

theorem evenRising_succ' (c : ℝ) (q : ℕ) :
    evenRising c (q + 1) = c * evenRising (c + 2) q := by
  rw [evenRising, Finset.prod_range_succ', evenRising, mul_comm]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    push_cast; ring

theorem evenRising_pos {c : ℝ} (hc : 0 < c) (q : ℕ) : 0 < evenRising c q :=
  Finset.prod_pos fun i _ => by positivity

/-- The product `(m + 1) (m + 2) ⋯ (m + k)`. -/
def facRatio (m k : ℕ) : ℝ := ∏ i ∈ Finset.range k, ((m : ℝ) + 1 + (i : ℝ))

theorem facRatio_zero (m : ℕ) : facRatio m 0 = 1 := by simp [facRatio]

theorem facRatio_succ (m k : ℕ) : facRatio m (k + 1) = facRatio m k * ((m : ℝ) + 1 + (k : ℝ)) :=
  Finset.prod_range_succ _ _

theorem facRatio_succ' (m k : ℕ) : facRatio m (k + 1) = ((m : ℝ) + 1) * facRatio (m + 1) k := by
  rw [facRatio, Finset.prod_range_succ', facRatio, mul_comm]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    push_cast; ring

theorem facRatio_pos (m k : ℕ) : 0 < facRatio m k := Finset.prod_pos fun i _ => by positivity

/-! ## Monomials -/

/-- The coefficient of the monic harmonic `m_j` in `x^(j + 2 q)`. -/
def monomialCoeff (d : ℝ) (m q : ℕ) : ℝ :=
  facRatio m (2 * q) / (2 ^ q * (q.factorial : ℝ) * evenRising (2 * (m : ℝ) + d - 1) q)

theorem monomialCoeff_zero (d : ℝ) (m : ℕ) : monomialCoeff d m 0 = 1 := by
  simp [monomialCoeff, facRatio_zero, evenRising_zero]

theorem monomialCoeff_pos {d : ℝ} (hd : 3 ≤ d) (m q : ℕ) : 0 < monomialCoeff d m q := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 := evenRising_pos (show 0 < 2 * (m : ℝ) + d - 1 by linarith) q
  have h2 := facRatio_pos m (2 * q)
  unfold monomialCoeff
  positivity

theorem monomialCoeff_step_zero {d : ℝ} (hd : 3 ≤ d) (q : ℕ) :
    monomialCoeff d 0 (q + 1) = recCoeff d 0 * monomialCoeff d 1 q := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h1 : d - 1 ≠ 0 := by linarith
  have h3 := (evenRising_pos (show 0 < d + 1 by linarith) q).ne'
  have hf : (q.factorial : ℝ) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  rw [monomialCoeff, monomialCoeff, recCoeff_zero, show 2 * (q + 1) = 2 * q + 1 + 1 by ring,
    facRatio_succ, facRatio_succ', evenRising_succ', Nat.factorial_succ, pow_succ]
  rw [show 2 * ((0 : ℕ) : ℝ) + d - 1 = d - 1 by push_cast; ring,
    show d - 1 + 2 = d + 1 by ring, show 2 * ((1 : ℕ) : ℝ) + d - 1 = d + 1 by push_cast; ring]
  push_cast
  have h4 : (q : ℝ) + 1 ≠ 0 := by linarith
  field_simp
  ring

theorem monomialCoeff_step_succ {d : ℝ} (hd : 3 ≤ d) (m q : ℕ) :
    monomialCoeff d (m + 1) (q + 1) =
      monomialCoeff d m (q + 1) + recCoeff d (m + 1) * monomialCoeff d (m + 2) q := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : 2 * (m : ℝ) + d - 1 ≠ 0 := by linarith
  have h2 : 2 * (m : ℝ) + d + 1 ≠ 0 := by linarith
  have h2' : 2 * (m : ℝ) + d + 1 + 2 * q ≠ 0 := by linarith
  have h3 := (evenRising_pos (show 0 < 2 * (m : ℝ) + d + 3 by linarith) q).ne'
  have h5 := (evenRising_pos (show 0 < 2 * (m : ℝ) + d + 1 by linarith) q).ne'
  have hf : (q.factorial : ℝ) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  have h4 : (q : ℝ) + 1 ≠ 0 := by linarith
  have h6 : (m : ℝ) + 2 ≠ 0 := by linarith
  have e1 : evenRising (2 * (m : ℝ) + d + 1) q =
      (2 * (m : ℝ) + d + 1) * evenRising (2 * (m : ℝ) + d + 3) q
        / (2 * (m : ℝ) + d + 1 + 2 * q) := by
    rw [eq_div_iff h2', ← evenRising_succ, evenRising_succ']
    congr 2; ring
  have e2 : facRatio (m + 1) (2 * q) * ((m : ℝ) + 2 + 2 * q) =
      ((m : ℝ) + 2) * facRatio (m + 2) (2 * q) := by
    have := (facRatio_succ (m + 1) (2 * q)).symm.trans (facRatio_succ' (m + 1) (2 * q))
    push_cast at this
    linear_combination this
  have e3 : facRatio (m + 2) (2 * q) =
      facRatio (m + 1) (2 * q) * ((m : ℝ) + 2 + 2 * q) / ((m : ℝ) + 2) := by
    rw [eq_div_iff h6, e2]; ring
  rw [monomialCoeff, monomialCoeff, monomialCoeff, recCoeff_succ, e3,
    show facRatio (m + 1) (2 * (q + 1)) = facRatio (m + 1) (2 * q) * ((m : ℝ) + 2 + 2 * q)
      * ((m : ℝ) + 3 + 2 * q) by
        rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, facRatio_succ, facRatio_succ]
        push_cast; ring,
    show facRatio m (2 * (q + 1)) = ((m : ℝ) + 1) * (facRatio (m + 1) (2 * q)
      * ((m : ℝ) + 2 + 2 * q)) by
        rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, facRatio_succ', facRatio_succ]
        push_cast; ring,
    show evenRising (2 * ((m + 1 : ℕ) : ℝ) + d - 1) (q + 1) =
      (2 * (m : ℝ) + d + 1) * evenRising (2 * (m : ℝ) + d + 3) q by
        rw [evenRising_succ']; push_cast; congr 2 <;> ring,
    show evenRising (2 * ((m : ℕ) : ℝ) + d - 1) (q + 1) =
      (2 * (m : ℝ) + d - 1) * ((2 * (m : ℝ) + d + 1) * evenRising (2 * (m : ℝ) + d + 3) q
        / (2 * (m : ℝ) + d + 1 + 2 * q)) by
        rw [evenRising_succ', ← e1]; congr 2; ring,
    show evenRising (2 * ((m + 2 : ℕ) : ℝ) + d - 1) q = evenRising (2 * (m : ℝ) + d + 3) q by
        push_cast; congr 1; ring, Nat.factorial_succ, pow_succ]
  push_cast
  generalize evenRising (2 * (m : ℝ) + d + 3) q = Y at *
  generalize facRatio (m + 1) (2 * q) = G at *
  generalize (q.factorial : ℝ) = f at *
  have h7 : (2 : ℝ) ^ q ≠ 0 := by positivity
  generalize (2 : ℝ) ^ q = w at *
  generalize (m : ℝ) = m at *
  generalize (q : ℝ) = q at *
  have b1 : m * 2 + d - 1 ≠ 0 := by rwa [mul_comm]
  have b2 : m * 2 + d + 1 ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

/-- The expansion of a monomial. -/
theorem monicCoeff_X_pow {d : ℝ} (hd : 3 ≤ d) (k : ℕ) : ∀ m : ℕ,
    (∀ q, k = m + 2 * q → monicCoeff d m (X ^ k) = monomialCoeff d m q) ∧
      ((∀ q, k ≠ m + 2 * q) → monicCoeff d m (X ^ k) = 0) := by
  induction k with
  | zero =>
    intro m
    have h : (X : ℝ[X]) ^ 0 = monicHarmonic d 0 := by simp [monicHarmonic]
    rw [h, monicCoeff_self]
    refine ⟨fun q hq => ?_, fun hq => ?_⟩
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ q = 0 := by omega
      simp [monomialCoeff_zero]
    · have : 0 ≠ m := fun h => hq 0 (by omega)
      simp [this]
  | succ k ih =>
    intro m
    rw [pow_succ']
    rcases m with _ | m
    · rw [monicCoeff_X_mul_zero]
      refine ⟨fun q hq => ?_, fun hq => ?_⟩
      · obtain ⟨q, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
        rw [(ih 1).1 q (by omega), monomialCoeff_step_zero hd]
      · rw [(ih 1).2 fun q h => hq (q + 1) (by omega), mul_zero]
    · rw [monicCoeff_X_mul_succ]
      refine ⟨fun q hq => ?_, fun hq => ?_⟩
      · rcases q with _ | q
        · rw [(ih m).1 0 (by omega), (ih (m + 2)).2 (fun q h => by omega), monomialCoeff_zero,
            monomialCoeff_zero, mul_zero, add_zero]
        · rw [(ih m).1 (q + 1) (by omega), (ih (m + 2)).1 q (by omega),
            monomialCoeff_step_succ hd]
      · rw [(ih m).2 fun q h => hq q (by omega),
          (ih (m + 2)).2 fun q h => hq (q + 1) (by omega), mul_zero, add_zero]

/-! ## Descent -/

/-- The coefficient of the monic harmonic `m_m` of dimension `d'` in the monic harmonic
`m_(m + 2 q)` of dimension `d`. -/
def connCoeff (d' d : ℝ) (m q : ℕ) : ℝ :=
  evenRising (d - d') q * facRatio m (2 * q) / (2 ^ q * (q.factorial : ℝ) *
    (evenRising (d - 3 + 2 * (m : ℝ) + 2 * (q : ℝ)) q * evenRising (d' - 1 + 2 * (m : ℝ)) q))

theorem connCoeff_zero (d' d : ℝ) (m : ℕ) : connCoeff d' d m 0 = 1 := by
  simp [connCoeff, facRatio_zero, evenRising_zero]

theorem connCoeff_nonneg {d' d : ℝ} (hd' : 3 ≤ d') (h : d' ≤ d) (m q : ℕ) :
    0 ≤ connCoeff d' d m q := by
  rcases q with _ | q
  · rw [connCoeff_zero]; exact zero_le_one
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h1 := (evenRising_pos (show 0 < d' - 1 + 2 * (m : ℝ) by linarith) (q + 1)).le
  have h2 := (evenRising_pos
    (show 0 < d - 3 + 2 * (m : ℝ) + 2 * ((q + 1 : ℕ) : ℝ) by push_cast; linarith) (q + 1)).le
  have h3 := (facRatio_pos m (2 * (q + 1))).le
  have h4 : 0 ≤ evenRising (d - d') (q + 1) := Finset.prod_nonneg fun i _ => by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  unfold connCoeff
  positivity

theorem connCoeff_step_zero {d' d : ℝ} (hd' : 3 ≤ d') (h : d' ≤ d) (q : ℕ) :
    connCoeff d' d 0 (q + 1) =
      recCoeff d' 0 * connCoeff d' d 1 q - recCoeff d (2 * q) * connCoeff d' d 0 q := by
  have hd : 3 ≤ d := hd'.trans h
  have h1 : d' - 1 ≠ 0 := by linarith
  have h1' : d - 1 ≠ 0 := by linarith
  rcases q with _ | q
  · simp only [recCoeff_zero, connCoeff, evenRising_succ, evenRising_zero,
      show 2 * (0 + 1) = 0 + 1 + 1 from rfl, facRatio_succ, facRatio_zero, mul_zero]
    simp only [Nat.factorial]
    push_cast
    have h2 : d - 3 + 2 ≠ 0 := by linarith
    have h3 : d - 3 + 2 = d - 1 := by ring
    simp only [mul_zero, add_zero, zero_add, mul_one, one_mul, pow_one, pow_zero, h3]
    field_simp
    ring
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hf : (q.factorial : ℝ) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  have h4 : (q : ℝ) + 1 ≠ 0 := by linarith
  have h4' : (q : ℝ) + 2 ≠ 0 := by linarith
  have h7 : (2 : ℝ) ^ q ≠ 0 := by positivity
  -- the three products that occur
  have hZ := (evenRising_pos (show 0 < d + 3 + 2 * (q : ℝ) by linarith) q).ne'
  have hY := (evenRising_pos (show 0 < d' + 1 by linarith) q).ne'
  have a1 : d + 1 + 2 * (q : ℝ) ≠ 0 := by linarith
  have a2 : d + 3 + 4 * (q : ℝ) ≠ 0 := by linarith
  have a3 : d + 1 + 4 * (q : ℝ) ≠ 0 := by linarith
  have a4 : d - 1 + 2 * (q : ℝ) ≠ 0 := by linarith
  have a5 : d' + 1 + 2 * (q : ℝ) ≠ 0 := by linarith
  set Z := evenRising (d + 3 + 2 * (q : ℝ)) q with hZd
  set Y := evenRising (d' + 1) q with hYd
  set A := evenRising (d - d') q with hAd
  set G := facRatio 1 (2 * q) with hGd
  have z1 : evenRising (d - 3 + 2 * ((0 : ℕ) : ℝ) + 2 * ((q + 1 + 1 : ℕ) : ℝ)) (q + 1 + 1) =
      (d + 1 + 2 * q) * (Z * (d + 3 + 4 * q)) := by
    rw [evenRising_succ', evenRising_succ]
    push_cast
    rw [show d - 3 + 2 * 0 + 2 * ((q : ℝ) + 1 + 1) + 2 = d + 3 + 2 * (q : ℝ) by ring, ← hZd]
    ring
  have z2 : evenRising (d - 3 + 2 * ((1 : ℕ) : ℝ) + 2 * ((q + 1 : ℕ) : ℝ)) (q + 1) =
      (d + 1 + 2 * q) * Z := by
    rw [evenRising_succ']
    push_cast
    rw [show d - 3 + 2 * 1 + 2 * ((q : ℝ) + 1) + 2 = d + 3 + 2 * (q : ℝ) by ring, ← hZd]
    ring
  have z3 : evenRising (d - 3 + 2 * ((0 : ℕ) : ℝ) + 2 * ((q + 1 : ℕ) : ℝ)) (q + 1) =
      (d - 1 + 2 * q) * ((d + 1 + 2 * q) * Z / (d + 1 + 4 * q)) := by
    have : evenRising (d + 1 + 2 * (q : ℝ)) q = (d + 1 + 2 * q) * Z / (d + 1 + 4 * q) := by
      rw [eq_div_iff a3, hZd]
      have := (evenRising_succ (d + 1 + 2 * (q : ℝ)) q).symm.trans (evenRising_succ' _ _)
      rw [show d + 1 + 2 * (q : ℝ) + 2 = d + 3 + 2 * (q : ℝ) by ring] at this
      linear_combination this
    rw [evenRising_succ', ← this]
    push_cast
    rw [show d - 3 + 2 * 0 + 2 * ((q : ℝ) + 1) + 2 = d + 1 + 2 * (q : ℝ) by ring]
    ring
  have y1 : evenRising (d' - 1 + 2 * ((0 : ℕ) : ℝ)) (q + 1 + 1) =
      (d' - 1) * (Y * (d' + 1 + 2 * q)) := by
    rw [evenRising_succ', evenRising_succ]
    push_cast
    rw [show d' - 1 + 2 * 0 + 2 = d' + 1 by ring, ← hYd]
    ring
  have y2 : evenRising (d' - 1 + 2 * ((1 : ℕ) : ℝ)) (q + 1) = Y * (d' + 1 + 2 * q) := by
    rw [evenRising_succ]
    push_cast
    rw [show d' - 1 + 2 * 1 = d' + 1 by ring, ← hYd]
  have y3 : evenRising (d' - 1 + 2 * ((0 : ℕ) : ℝ)) (q + 1) = (d' - 1) * Y := by
    rw [evenRising_succ']
    push_cast
    rw [show d' - 1 + 2 * 0 + 2 = d' + 1 by ring, ← hYd]
    ring
  have g1 : facRatio 0 (2 * (q + 1 + 1)) =
      G * (2 * q + 2) * (2 * q + 3) * (2 * q + 4) := by
    rw [show 2 * (q + 1 + 1) = 2 * q + 1 + 1 + 1 + 1 by ring, facRatio_succ', facRatio_succ,
      facRatio_succ, facRatio_succ, ← hGd]
    push_cast; ring
  have g2 : facRatio 1 (2 * (q + 1)) = G * (2 * q + 2) * (2 * q + 3) := by
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, facRatio_succ, facRatio_succ, ← hGd]
    push_cast; ring
  have g3 : facRatio 0 (2 * (q + 1)) = G * (2 * q + 2) := by
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, facRatio_succ', facRatio_succ, ← hGd]
    push_cast; ring
  rw [show 2 * (q + 1) = (2 * q + 1) + 1 by ring, recCoeff_succ, recCoeff_zero, connCoeff,
    connCoeff, connCoeff, z1, z2, z3, y1, y2, y3, g1, g2, g3, evenRising_succ _ (q + 1),
    evenRising_succ _ q, ← hAd, Nat.factorial_succ (q + 1), Nat.factorial_succ q, pow_succ,
    pow_succ]
  push_cast
  rw [show 2 * (2 * (q : ℝ) + 1) + d - 1 = d + 1 + 4 * q by ring,
    show 2 * (2 * (q : ℝ) + 1) + d + 1 = d + 3 + 4 * q by ring,
    show (q : ℝ) + 1 + 1 = q + 2 by ring]
  clear_value Z Y A G
  generalize (q.factorial : ℝ) = f at *
  generalize (2 : ℝ) ^ q = w at *
  generalize (q : ℝ) = q at *
  field_simp
  ring

/-- The rational identity behind the step from `q` to `q + 1` in the connection formula. -/
theorem connId {m q d e : ℝ} (h1 : q+1 ≠ 0) (h2 : d+1+2*m+4*q ≠ 0) (h3 : d-1+2*m+2*q ≠ 0) (h4 :
    e-1+2*m ≠ 0) :
  (d-e+2*q)*(m+3+2*q)/(2*(q+1)*(d+1+2*m+4*q)) =
      (d-e+2*q)*(m+1)*(e+1+2*m+2*q)/(2*(q+1)*(d-1+2*m+2*q)*(e-1+2*m))
   + (m+e-2)/(e-1+2*m) - (m+2*q+d-2)*(e+1+2*m+2*q)/((d+1+2*m+4*q)*(d-1+2*m+2*q)) := by
  have h0 : (2:ℝ) * (q+1) ≠ 0 := mul_ne_zero two_ne_zero h1
  rw [div_add_div _ _ (mul_ne_zero (mul_ne_zero h0 h3) h4) h4, div_sub_div _ _ (mul_ne_zero
      (mul_ne_zero (mul_ne_zero h0 h3) h4) h4) (mul_ne_zero h2 h3), div_eq_div_iff (mul_ne_zero h0
      h2) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h3) h4) h4) (mul_ne_zero h2 h3))]
  ring

/-- `connId` with the common factors put back. -/
theorem connId_scaled {m q d e A G w f Z Y : ℝ} (h1 : q+1 ≠ 0) (h2 : d+1+2*m+4*q ≠ 0) (h3 :
    d-1+2*m+2*q ≠ 0) (h4 : e-1+2*m ≠ 0)
  (a3 : d-1+2*m+4*q ≠ 0) (a4 : e+1+2*m ≠ 0) (a5 : e+1+2*m+2*q ≠ 0) (h6 : m+2≠0) (hw : w ≠ 0) (hf :
      f ≠ 0) (hZ : Z ≠ 0) (hY : Y ≠ 0) :
   A * (d - e + 2 * q) * (G * (m + 2 + 2 * q) * (m + 3 + 2 * q)) / (w * 2 * ((q + 1) * f) * (Z * (d
       + 1 + 2 * m + 4 * q) * ((e + 1 + 2 * m) * Y))) =
    A * (d - e + 2 * q) * ((m+1)*(G * (m + 2 + 2 * q))) / (w * 2 * ((q + 1) * f) * ((d - 1 + 2 * m
        + 2 * q) * Z * ((e - 1 + 2 * m) * ((e + 1 + 2 * m) * Y / (e + 1 + 2 * m + 2 * q))))) +
   (m+2)*(m+e-2)/((e-1+2*m)*(e+1+2*m)) * (A * (G * (m + 2 + 2 * q) / (m+2)) / (w * f * (Z * Y))) -
   (m + 2 * q+2)*(m+2*q+d-2)/((d-1+2*m+4*q)*(d+1+2*m+4*q)) * (A * G / (w * f * ((d - 1 + 2 * m + 2
       * q) * Z / (d - 1 + 2 * m + 4 * q) * ((e + 1 + 2 * m) * Y / (e + 1 + 2 * m + 2 * q))))) := by
  have key := connId h1 h2 h3 h4
  set K := A * G * (m+2+2*q) / (w*f*Z*Y*(e+1+2*m)) with hK
  have e1 : A * (d - e + 2 * q) * (G * (m + 2 + 2 * q) * (m + 3 + 2 * q)) / (w * 2 * ((q + 1) * f)
      * (Z * (d + 1 + 2 * m + 4 * q) * ((e + 1 + 2 * m) * Y))) = K *
      ((d-e+2*q)*(m+3+2*q)/(2*(q+1)*(d+1+2*m+4*q))) := by
    rw [hK, div_mul_div_comm]; congr 1 <;> ring
  have e2 : A * (d - e + 2 * q) * ((m+1)*(G * (m + 2 + 2 * q))) / (w * 2 * ((q + 1) * f) * ((d - 1
      + 2 * m + 2 * q) * Z * ((e - 1 + 2 * m) * ((e + 1 + 2 * m) * Y / (e + 1 + 2 * m + 2 * q)))))
      = K * ((d-e+2*q)*(m+1)*(e+1+2*m+2*q)/(2*(q+1)*(d-1+2*m+2*q)*(e-1+2*m))) := by
    rw [hK]
    generalize e+1+2*m = a at *
    generalize a + 2*q = b at *
    generalize e-1+2*m = c at *
    generalize d - 1 + 2 * m + 2 * q = g at *
    field_simp
  have e3 : (m+2)*(m+e-2)/((e-1+2*m)*(e+1+2*m)) * (A * (G * (m + 2 + 2 * q) / (m+2)) / (w * f * (Z
      * Y))) = K * ((m+e-2)/(e-1+2*m)) := by
    rw [hK]
    generalize e+1+2*m = a at *
    generalize e-1+2*m = c at *
    field_simp
  have e4 : (m + 2 * q+2)*(m+2*q+d-2)/((d-1+2*m+4*q)*(d+1+2*m+4*q)) * (A * G / (w * f * ((d - 1 + 2
      * m + 2 * q) * Z / (d - 1 + 2 * m + 4 * q) * ((e + 1 + 2 * m) * Y / (e + 1 + 2 * m + 2 *
      q))))) = K * ((m+2*q+d-2)*(e+1+2*m+2*q)/((d+1+2*m+4*q)*(d-1+2*m+2*q))) := by
    rw [hK]
    generalize e+1+2*m = a at *
    generalize a + 2*q = b at *
    generalize d - 1 + 2 * m + 2 * q = g at *
    generalize d - 1 + 2 * m + 4 * q = i at *
    generalize d + 1 + 2 * m + 4 * q = k at *
    field_simp
    ring
  rw [e1, e2, e3, e4]
  linear_combination K * key

theorem connCoeff_step_succ {d' d : ℝ} (hd' : 3 ≤ d') (h : d' ≤ d) (m q : ℕ) :
    connCoeff d' d (m + 1) (q + 1) = connCoeff d' d m (q + 1)
      + recCoeff d' (m + 1) * connCoeff d' d (m + 2) q
      - recCoeff d (m + 1 + 2 * q) * connCoeff d' d (m + 1) q := by
  have hd : 3 ≤ d := hd'.trans h
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hf : (q.factorial : ℝ) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  have h4 : (q : ℝ) + 1 ≠ 0 := by linarith
  have h6 : (m : ℝ) + 2 ≠ 0 := by linarith
  have h7 : (2 : ℝ) ^ q ≠ 0 := by positivity
  have hZ := (evenRising_pos (show 0 < d + 1 + 2 * (m : ℝ) + 2 * q by linarith) q).ne'
  have hY := (evenRising_pos (show 0 < d' + 3 + 2 * (m : ℝ) by linarith) q).ne'
  have a1 : d - 1 + 2 * (m : ℝ) + 2 * q ≠ 0 := by linarith
  have a2 : d + 1 + 2 * (m : ℝ) + 4 * q ≠ 0 := by linarith
  have a3 : d - 1 + 2 * (m : ℝ) + 4 * q ≠ 0 := by linarith
  have a4 : d' + 1 + 2 * (m : ℝ) ≠ 0 := by linarith
  have a5 : d' + 1 + 2 * (m : ℝ) + 2 * q ≠ 0 := by linarith
  have a6 : d' - 1 + 2 * (m : ℝ) ≠ 0 := by linarith
  set Z := evenRising (d + 1 + 2 * (m : ℝ) + 2 * q) q with hZd
  set Y := evenRising (d' + 3 + 2 * (m : ℝ)) q with hYd
  set A := evenRising (d - d') q with hAd
  set G := facRatio (m + 1) (2 * q) with hGd
  have zz : evenRising (d - 1 + 2 * (m : ℝ) + 2 * q) q =
      (d - 1 + 2 * m + 2 * q) * Z / (d - 1 + 2 * m + 4 * q) := by
    rw [eq_div_iff a3, hZd]
    have := (evenRising_succ (d - 1 + 2 * (m : ℝ) + 2 * q) q).symm.trans (evenRising_succ' _ _)
    rw [show d - 1 + 2 * (m : ℝ) + 2 * q + 2 = d + 1 + 2 * (m : ℝ) + 2 * q by ring] at this
    linear_combination this
  have yy : evenRising (d' + 1 + 2 * (m : ℝ)) q =
      (d' + 1 + 2 * m) * Y / (d' + 1 + 2 * m + 2 * q) := by
    rw [eq_div_iff a5, hYd]
    have := (evenRising_succ (d' + 1 + 2 * (m : ℝ)) q).symm.trans (evenRising_succ' _ _)
    rw [show d' + 1 + 2 * (m : ℝ) + 2 = d' + 3 + 2 * (m : ℝ) by ring] at this
    linear_combination this
  have z1 : evenRising (d - 3 + 2 * ((m + 1 : ℕ) : ℝ) + 2 * ((q + 1 : ℕ) : ℝ)) (q + 1) =
      Z * (d + 1 + 2 * m + 4 * q) := by
    rw [evenRising_succ]
    push_cast
    rw [show d - 3 + 2 * ((m : ℝ) + 1) + 2 * ((q : ℝ) + 1) = d + 1 + 2 * (m : ℝ) + 2 * q by ring,
      ← hZd]
    ring
  have z2 : evenRising (d - 3 + 2 * (m : ℝ) + 2 * ((q + 1 : ℕ) : ℝ)) (q + 1) =
      (d - 1 + 2 * m + 2 * q) * Z := by
    rw [evenRising_succ']
    push_cast
    rw [show d - 3 + 2 * (m : ℝ) + 2 * ((q : ℝ) + 1) + 2 = d + 1 + 2 * (m : ℝ) + 2 * q by ring,
      ← hZd]
    ring
  have z3 : evenRising (d - 3 + 2 * ((m + 2 : ℕ) : ℝ) + 2 * (q : ℝ)) q = Z := by
    rw [hZd]; push_cast; congr 1; ring
  have z4 : evenRising (d - 3 + 2 * ((m + 1 : ℕ) : ℝ) + 2 * (q : ℝ)) q =
      (d - 1 + 2 * m + 2 * q) * Z / (d - 1 + 2 * m + 4 * q) := by
    rw [← zz]; push_cast; congr 1; ring
  have y1 : evenRising (d' - 1 + 2 * ((m + 1 : ℕ) : ℝ)) (q + 1) = (d' + 1 + 2 * m) * Y := by
    rw [evenRising_succ']
    push_cast
    rw [show d' - 1 + 2 * ((m : ℝ) + 1) + 2 = d' + 3 + 2 * (m : ℝ) by ring, ← hYd]
    ring
  have y2 : evenRising (d' - 1 + 2 * (m : ℝ)) (q + 1) =
      (d' - 1 + 2 * m) * ((d' + 1 + 2 * m) * Y / (d' + 1 + 2 * m + 2 * q)) := by
    rw [evenRising_succ', ← yy]
    congr 2; ring
  have y3 : evenRising (d' - 1 + 2 * ((m + 2 : ℕ) : ℝ)) q = Y := by
    rw [hYd]; push_cast; congr 1; ring
  have y4 : evenRising (d' - 1 + 2 * ((m + 1 : ℕ) : ℝ)) q =
      (d' + 1 + 2 * m) * Y / (d' + 1 + 2 * m + 2 * q) := by
    rw [← yy]; push_cast; congr 1; ring
  have g1 : facRatio (m + 1) (2 * (q + 1)) = G * (m + 2 + 2 * q) * (m + 3 + 2 * q) := by
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, facRatio_succ, facRatio_succ, ← hGd]
    push_cast; ring
  have g2 : facRatio m (2 * (q + 1)) = (m + 1) * (G * (m + 2 + 2 * q)) := by
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, facRatio_succ', facRatio_succ, ← hGd]
    push_cast; ring
  have g3 : facRatio (m + 2) (2 * q) = G * (m + 2 + 2 * q) / (m + 2) := by
    have := (facRatio_succ (m + 1) (2 * q)).symm.trans (facRatio_succ' (m + 1) (2 * q))
    push_cast at this
    rw [eq_div_iff h6, hGd]
    linear_combination -this
  rw [show m + 1 + 2 * q = (m + 2 * q) + 1 by ring, recCoeff_succ, recCoeff_succ, connCoeff,
    connCoeff, connCoeff, connCoeff, z1, z2, z3, z4, y1, y2, y3, y4, g1, g2, g3, ← hGd,
    evenRising_succ _ q, ← hAd, Nat.factorial_succ q, pow_succ]
  push_cast
  rw [show 2 * ((m : ℝ) + 2 * q) + d - 1 = d - 1 + 2 * m + 4 * q by ring,
    show 2 * ((m : ℝ) + 2 * q) + d + 1 = d + 1 + 2 * m + 4 * q by ring,
    show 2 * (m : ℝ) + d' - 1 = d' - 1 + 2 * m by ring,
    show 2 * (m : ℝ) + d' + 1 = d' + 1 + 2 * m by ring]
  clear_value Z Y A G
  generalize (q.factorial : ℝ) = f at *
  generalize (2 : ℝ) ^ q = w at *
  generalize (q : ℝ) = q at *
  generalize (m : ℝ) = m at *
  linear_combination connId_scaled (A := A) (G := G) (w := w) (f := f) (Z := Z) (Y := Y)
    h4 a2 a1 a6 a3 a4 a5 h6 h7 hf hZ hY

/-- (F2) of the written proof in the monic normalisation. -/
theorem monicCoeff_monicHarmonic {d' d : ℝ} (hd' : 3 ≤ d') (h : d' ≤ d) (k : ℕ) : ∀ m : ℕ,
    (∀ q, k = m + 2 * q → monicCoeff d' m (monicHarmonic d k) = connCoeff d' d m q) ∧
      ((∀ q, k ≠ m + 2 * q) → monicCoeff d' m (monicHarmonic d k) = 0) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro m
    match k with
    | 0 =>
      have h : monicHarmonic d 0 = monicHarmonic d' 0 := by simp [monicHarmonic]
      rw [h, monicCoeff_self]
      refine ⟨fun q hq => ?_, fun hq => ?_⟩
      · obtain ⟨rfl, rfl⟩ : m = 0 ∧ q = 0 := by omega
        simp [connCoeff_zero]
      · have : 0 ≠ m := fun h => hq 0 (by omega)
        simp [this]
    | 1 =>
      have h : monicHarmonic d 1 = monicHarmonic d' 1 := by simp [monicHarmonic]
      rw [h, monicCoeff_self]
      refine ⟨fun q hq => ?_, fun hq => ?_⟩
      · obtain ⟨rfl, rfl⟩ : m = 1 ∧ q = 0 := by omega
        simp [connCoeff_zero]
      · have : 1 ≠ m := fun h => hq 0 (by omega)
        simp [this]
    | k + 2 =>
      have i1 := ih (k + 1) (by omega)
      have i0 := ih k (by omega)
      rw [monicHarmonic, map_sub, monicCoeff_C_mul]
      rcases m with _ | m
      · rw [monicCoeff_X_mul_zero]
        refine ⟨fun q hq => ?_, fun hq => ?_⟩
        · obtain ⟨q, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
          obtain rfl : k = 2 * q := by omega
          rw [(i1 1).1 q (by omega), (i0 0).1 q (by omega), connCoeff_step_zero hd' h]
        · rw [(i1 1).2 fun q h => hq (q + 1) (by omega),
            (i0 0).2 fun q h => hq (q + 1) (by omega)]
          ring
      · rw [monicCoeff_X_mul_succ]
        refine ⟨fun q hq => ?_, fun hq => ?_⟩
        · rcases q with _ | q
          · rw [(i1 m).1 0 (by omega), (i1 (m + 2)).2 (fun q h => by omega),
              (i0 (m + 1)).2 (fun q h => by omega), connCoeff_zero, connCoeff_zero]
            ring
          · obtain rfl : k = m + 1 + 2 * q := by omega
            rw [(i1 m).1 (q + 1) (by omega), (i1 (m + 2)).1 q (by omega),
              (i0 (m + 1)).1 q (by omega), connCoeff_step_succ hd' h]
        · rw [(i1 m).2 fun q h => hq q (by omega),
            (i1 (m + 2)).2 fun q h => hq (q + 1) (by omega),
            (i0 (m + 1)).2 fun q h => hq (q + 1) (by omega)]
          ring

theorem monicCoeff_monicHarmonic_nonneg {d' d : ℝ} (hd' : 3 ≤ d') (h : d' ≤ d) (k m : ℕ) :
    0 ≤ monicCoeff d' m (monicHarmonic d k) := by
  obtain ⟨h1, h2⟩ := monicCoeff_monicHarmonic hd' h k m
  by_cases hq : ∃ q, k = m + 2 * q
  · obtain ⟨q, hq⟩ := hq
    rw [h1 q hq]
    exact connCoeff_nonneg hd' h m q
  · push Not at hq
    rw [h2 hq]

/-- A coefficient in dimension `d'` as a combination of the coefficients in dimension `d`. -/
theorem monicCoeff_descent (d' d : ℝ) (p : ℝ[X]) (m : ℕ) (s : Finset ℕ)
    (hs : ∀ j ∉ s, monicCoeff d j p = 0) :
    monicCoeff d' m p = ∑ j ∈ s, monicCoeff d j p * monicCoeff d' m (monicHarmonic d j) := by
  have : p = ∑ j ∈ s, monicCoeff d j p • monicHarmonic d j := by
    conv_lhs => rw [← (monicBasis d).linearCombination_repr p, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset (s := s)]
    · simp only [monicBasis_apply]; rfl
    · intro j hj
      by_contra h
      exact (Finsupp.mem_support_iff.1 hj) (hs j h)
    · intro j _; simp
  conv_lhs => rw [this, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- The coefficients vanish outside the support of the expansion. -/
theorem monicCoeff_support (d : ℝ) (p : ℝ[X]) :
    ∀ j ∉ ((monicBasis d).repr p).support, monicCoeff d j p = 0 := fun _ hj =>
  Finsupp.notMem_support_iff.1 hj

end SharpCriticalDimensionsStringResidues
