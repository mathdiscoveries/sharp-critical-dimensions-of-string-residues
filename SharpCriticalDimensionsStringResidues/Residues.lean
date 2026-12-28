/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.LevelThree
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# The residue polynomials

For `n ≥ 1` the two quotients in the definition of `R_n` are exact, `P_n` has degree `n - 1` and parity `(-1)^(n-1)`, and
`R_n` and `S_n` are even of degree `2 n` and `2 n + 2`. For `n ≥ 3`, with `A_n = ∏_{j=2}^{n-2} (t + j)`, the
polynomial `R_n` is `P_n A_n q_n` with an even quartic `q_n` that has positive coefficients, and also
a combination of `x² P_n²`, `P_n²` and `P_n A_n` with positive coefficients.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial

theorem tVar_eval (n : ℕ) (x : ℝ) : (tVar n).eval x = n / 2 * (x - 1) := by simp [tVar]

theorem uVar_eval (n : ℕ) (x : ℝ) : (uVar n).eval x = -(n / 2 * (x + 1)) := by simp [uVar]

theorem uVar_eq (n : ℕ) : uVar n = -(tVar n + C (n : ℝ)) := by
  refine Polynomial.funext fun x => ?_
  simp [uVar_eval, tVar_eval]; ring

theorem polyP_eval (n : ℕ) (x : ℝ) :
    (polyP n).eval x = ∏ j ∈ Finset.Icc 1 (n - 1), ((n : ℝ) / 2 * (x - 1) + j) := by
  simp [polyP, eval_prod, tVar_eval]

theorem polyP_eval_neg {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (polyP n).eval (-x) = (-1) ^ (n - 1) * (polyP n).eval x := by
  have hc : (Finset.Icc 1 (n - 1)).card = n - 1 := by simp
  rw [polyP_eval, polyP_eval, ← hc, ← Finset.prod_const, hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_nbij' (fun j => n - j) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj; omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    rw [Nat.cast_sub (by omega)]
    ring

theorem tVar_add_natDegree {n : ℕ} (hn : 1 ≤ n) (a : ℝ) : (tVar n + C a).natDegree = 1 := by
  have h : tVar n + C a = C ((n : ℝ) / 2) * X + C (a - n / 2) := by
    refine Polynomial.funext fun x => ?_
    simp [tVar_eval]; ring
  rw [h]
  exact natDegree_linear (by positivity)

theorem uVar_add_natDegree {n : ℕ} (hn : 1 ≤ n) (a : ℝ) : (uVar n + C a).natDegree = 1 := by
  have h : uVar n + C a = C (-((n : ℝ) / 2)) * X + C (a - n / 2) := by
    refine Polynomial.funext fun x => ?_
    simp [uVar_eval]; ring
  rw [h]
  exact natDegree_linear (neg_ne_zero.2 (by positivity))

theorem ne_zero_of_natDegree_one {p : ℝ[X]} (h : p.natDegree = 1) : p ≠ 0 := by
  rintro rfl; simp at h

theorem polyP_natDegree {n : ℕ} (hn : 1 ≤ n) : (polyP n).natDegree = n - 1 := by
  rw [polyP, natDegree_prod _ (fun j : ℕ => tVar n + C (j : ℝ)) fun j _ => ne_zero_of_natDegree_one (tVar_add_natDegree hn j),
    Finset.sum_congr rfl fun (j : ℕ) _ => tVar_add_natDegree hn (j : ℝ)]
  simp

theorem polyP_ne_zero {n : ℕ} (hn : 1 ≤ n) : polyP n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => ne_zero_of_natDegree_one (tVar_add_natDegree hn j)

theorem tVar_add_one_dvd {n : ℕ} (hn : 1 ≤ n) :
    tVar n + 1 ∣ C (n : ℝ) * uVar n * polyP n ^ 2 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    refine Dvd.dvd.mul_right (Dvd.dvd.mul_left ?_ _) _
    rw [uVar_eq, Nat.cast_one, C_1, dvd_neg]
  · refine Dvd.dvd.mul_left (dvd_pow ?_ two_ne_zero) _
    have := Finset.dvd_prod_of_mem (fun j : ℕ => tVar n + C (j : ℝ))
      (show 1 ∈ Finset.Icc 1 (n - 1) by simp; omega)
    simpa [polyP] using this

theorem uVar_add_one_dvd {n : ℕ} (hn : 1 ≤ n) :
    uVar n + 1 ∣ C (n : ℝ) * tVar n * polyP n ^ 2 := by
  have e : uVar n + 1 = -(tVar n + C ((n : ℝ) - 1)) := by rw [uVar_eq]; simp; ring
  rw [e, neg_dvd]
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    refine Dvd.dvd.mul_right (Dvd.dvd.mul_left ?_ _) _
    simp
  · refine Dvd.dvd.mul_left (dvd_pow ?_ two_ne_zero) _
    have := Finset.dvd_prod_of_mem (fun j : ℕ => tVar n + C (j : ℝ))
      (show n - 1 ∈ Finset.Icc 1 (n - 1) by simp; omega)
    simpa [polyP, Nat.cast_sub hn] using this

theorem tVar_add_one_ne_zero {n : ℕ} (hn : 1 ≤ n) : tVar n + 1 ≠ 0 := by
  have := ne_zero_of_natDegree_one (tVar_add_natDegree hn 1)
  rwa [C_1] at this

theorem uVar_add_one_ne_zero {n : ℕ} (hn : 1 ≤ n) : uVar n + 1 ≠ 0 := by
  have := ne_zero_of_natDegree_one (uVar_add_natDegree hn 1)
  rwa [C_1] at this

/-- The first quotient in `R_n`. -/
def quotT (n : ℕ) : ℝ[X] := C (n : ℝ) * uVar n * polyP n ^ 2 / (tVar n + 1)

/-- The second quotient in `R_n`. -/
def quotU (n : ℕ) : ℝ[X] := C (n : ℝ) * tVar n * polyP n ^ 2 / (uVar n + 1)

theorem quotT_mul {n : ℕ} (hn : 1 ≤ n) :
    (tVar n + 1) * quotT n = C (n : ℝ) * uVar n * polyP n ^ 2 :=
  EuclideanDomain.mul_div_cancel' (tVar_add_one_ne_zero hn) (tVar_add_one_dvd hn)

theorem quotU_mul {n : ℕ} (hn : 1 ≤ n) :
    (uVar n + 1) * quotU n = C (n : ℝ) * tVar n * polyP n ^ 2 :=
  EuclideanDomain.mul_div_cancel' (uVar_add_one_ne_zero hn) (uVar_add_one_dvd hn)

theorem polyR_def (n : ℕ) : polyR n =
    -(C (1 / ((n : ℝ) + 1)) * (tVar n * uVar n * polyP n ^ 2) + quotT n + quotU n) := rfl

/-- Two polynomials with equal products by a nonzero polynomial have equal values. -/
theorem eval_eq_of_mul_eq {a p q : ℝ[X]} (ha : a ≠ 0) (h : a * p = a * q) (x : ℝ) :
    p.eval x = q.eval x := by rw [mul_left_cancel₀ ha h]

theorem quotT_eval_neg {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : (quotT n).eval (-x) = (quotU n).eval x := by
  have h : (uVar n + 1) * (quotT n).comp (-X) = (uVar n + 1) * quotU n := by
    rw [quotU_mul hn]
    refine Polynomial.funext fun y => ?_
    have := congrArg (eval (-y)) (quotT_mul hn)
    simp only [eval_mul, eval_add, eval_one, eval_C, eval_pow, tVar_eval, uVar_eval,
      polyP_eval_neg hn, eval_comp, eval_neg, eval_X] at this ⊢
    have h1 : ((-1 : ℝ) ^ (n - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [mul_pow, h1] at this
    linear_combination this
  have := eval_eq_of_mul_eq (uVar_add_one_ne_zero hn) h x
  simpa using this

theorem polyR_eval_neg {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : (polyR n).eval (-x) = (polyR n).eval x := by
  have h1 : ((-1 : ℝ) ^ (n - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have h2 := quotT_eval_neg hn x
  have h3 := quotT_eval_neg hn (-x)
  rw [neg_neg] at h3
  rw [polyR_def]
  simp only [eval_neg, eval_add, eval_mul, eval_C, eval_pow, tVar_eval, uVar_eval,
    polyP_eval_neg hn, h2, ← h3, mul_pow, h1]
  ring

theorem polyR_natDegree {n : ℕ} (hn : 1 ≤ n) : (polyR n).natDegree = 2 * n := by
  have hP := polyP_natDegree hn
  have hP0 := polyP_ne_zero hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have ht : (tVar n).natDegree = 1 := by simpa using tVar_add_natDegree hn 0
  have hu : (uVar n).natDegree = 1 := by simpa using uVar_add_natDegree hn 0
  have ht0 := ne_zero_of_natDegree_one ht
  have hu0 := ne_zero_of_natDegree_one hu
  have hc : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := by positivity
  have d1 : (C (1 / ((n : ℝ) + 1)) * (tVar n * uVar n * polyP n ^ 2)).natDegree = 2 * n := by
    rw [natDegree_C_mul hc, natDegree_mul (mul_ne_zero ht0 hu0) (pow_ne_zero _ hP0),
      natDegree_mul ht0 hu0, natDegree_pow, ht, hu, hP]
    omega
  have key : ∀ a b q : ℝ[X], a.natDegree = 1 → b.natDegree = 1 →
      (a + 1).natDegree = 1 → (a + 1) * q = C (n : ℝ) * b * polyP n ^ 2 →
      q.natDegree = 2 * n - 2 := by
    intro a b q _ hb ha1 h
    have h0 : C (n : ℝ) * b * polyP n ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (C_ne_zero.2 hn0) (ne_zero_of_natDegree_one hb)) (pow_ne_zero _ hP0)
    have hq : q ≠ 0 := by rintro rfl; rw [mul_zero] at h; exact h0 h.symm
    have := congrArg natDegree h
    rw [natDegree_mul (ne_zero_of_natDegree_one ha1) hq, mul_assoc, natDegree_C_mul hn0,
      natDegree_mul (ne_zero_of_natDegree_one hb) (pow_ne_zero _ hP0), natDegree_pow, ha1, hb,
      hP] at this
    omega
  have d2 := key _ _ _ ht hu (by simpa using tVar_add_natDegree hn 1) (quotT_mul hn)
  have d3 := key _ _ _ hu ht (by simpa using uVar_add_natDegree hn 1) (quotU_mul hn)
  rw [polyR_def, natDegree_neg, add_assoc, natDegree_add_eq_left_of_natDegree_lt, d1]
  rw [d1]
  exact lt_of_le_of_lt (natDegree_add_le _ _) (by rw [d2, d3]; simp; omega)

theorem polyR_eval_formula {n : ℕ} (hn : 1 ≤ n) (x t u : ℝ) (ht : t = n * (x - 1) / 2)
    (hu : u = -(n * (x + 1) / 2)) (h1 : t + 1 ≠ 0) (h2 : u + 1 ≠ 0) :
    (polyR n).eval x =
      -(t * u / (n + 1) + n * u / (t + 1) + n * t / (u + 1)) * (polyP n).eval x ^ 2 := by
  have e1 := congrArg (eval x) (quotT_mul hn)
  have e2 := congrArg (eval x) (quotU_mul hn)
  have t' : (tVar n).eval x = t := by rw [tVar_eval, ht]; ring
  have u' : (uVar n).eval x = u := by rw [uVar_eval, hu]; ring
  simp only [eval_mul, eval_add, eval_one, eval_C, eval_pow, t', u'] at e1 e2
  have e1' : (quotT n).eval x = n * u * (polyP n).eval x ^ 2 / (t + 1) := by
    rw [eq_div_iff h1]; linarith
  have e2' : (quotU n).eval x = n * t * (polyP n).eval x ^ 2 / (u + 1) := by
    rw [eq_div_iff h2]; linarith
  rw [polyR_def]
  simp only [eval_neg, eval_add, eval_mul, eval_C, eval_pow, t', u', e1', e2']
  ring

theorem polyR_one : polyR 1 = C (1 / 8) * (X ^ 2 + 15) := by
  have e1 : quotT 1 = -1 := mul_left_cancel₀ (tVar_add_one_ne_zero le_rfl) (by
    rw [quotT_mul le_rfl, polyP_one, uVar_eq]; simp)
  have e2 : quotU 1 = -1 := mul_left_cancel₀ (uVar_add_one_ne_zero le_rfl) (by
    rw [quotU_mul le_rfl, polyP_one, uVar_eq]; simp)
  rw [polyR_def, e1, e2, polyP_one]
  refine Polynomial.funext fun x => ?_
  simp [tVar, uVar]; ring

theorem polyR_two : polyR 2 = C (1 / 3) * (X ^ 4 + 11 * X ^ 2) := by
  have hn : 1 ≤ 2 := by norm_num
  have e1 : quotT 2 = C (-2) * (X * (X + 1)) := mul_left_cancel₀ (tVar_add_one_ne_zero hn) (by
    rw [quotT_mul hn, polyP_two]
    refine Polynomial.funext fun x => ?_
    simp [tVar, uVar]; ring)
  have e2 : quotU 2 = C (-2) * (X * (X - 1)) := mul_left_cancel₀ (uVar_add_one_ne_zero hn) (by
    rw [quotU_mul hn, polyP_two]
    refine Polynomial.funext fun x => ?_
    simp [tVar, uVar]; ring)
  rw [polyR_def, e1, e2, polyP_two]
  refine Polynomial.funext fun x => ?_
  simp [tVar, uVar]; ring

theorem polyS_one : polyS 1 = (X ^ 2 + 3) * (C (1 / 8) * (X ^ 2 + 15)) := by
  rw [polyS, polyR_one]

theorem polyS_eval (n : ℕ) (x : ℝ) : (polyS n).eval x = (x ^ 2 + 3) * (polyR n).eval x := by
  simp [polyS]

theorem polyS_natDegree {n : ℕ} (hn : 1 ≤ n) : (polyS n).natDegree = 2 * n + 2 := by
  have h2 : (X ^ 2 + 3 : ℝ[X]).natDegree = 2 := by
    have : (X ^ 2 + 3 : ℝ[X]) = X ^ 2 + C 3 := rfl
    rw [this]; exact natDegree_X_pow_add_C
  have hR := polyR_natDegree hn
  rw [polyS, natDegree_mul, h2, hR]
  · ring
  · rintro h; rw [h] at h2; simp at h2
  · rintro h; rw [h] at hR; simp at hR; omega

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
    polyP 1 = 1 ∧ polyR 1 = C (1 / 8) * (X ^ 2 + 15) ∧ polyR 2 = C (1 / 3) * (X ^ 4 + 11 * X ^ 2) :=
  ⟨fun _ hn => ⟨polyP_natDegree hn, polyP_eval_neg hn, tVar_add_one_dvd hn, uVar_add_one_dvd hn,
    fun x t u ht hu h1 h2 => polyR_eval_formula hn x t u ht hu h1 h2, polyR_natDegree hn,
    polyR_eval_neg hn, polyS_natDegree hn, fun x => by
      rw [polyS_eval, polyS_eval, polyR_eval_neg hn, neg_sq]⟩, polyP_one, polyR_one, polyR_two⟩

/-- At every level `n ≥ 1`, `lowestIndex f n` is the lowest allowed index. -/
theorem lowest_allowed_index (f : Family) (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {J : ℕ | IsAllowed f n J} (lowestIndex f n) := by
  cases f
  · refine ⟨⟨Nat.mod_le _ _, Nat.mod_mod _ _⟩, fun J hJ => ?_⟩
    change (n - 1) % 2 ≤ J
    rw [← hJ.2]; exact Nat.mod_le _ _
  · exact ⟨⟨Nat.zero_le _, rfl⟩, fun J _ => Nat.zero_le J⟩
  · exact ⟨⟨Nat.zero_le _, rfl⟩, fun J _ => Nat.zero_le J⟩

/-! ## The factorizations of `R_n` for `n ≥ 3` -/

/-- `A_n = ∏_{j=2}^{n-2} (t + j)`, used for `n ≥ 3`. -/
def polyA (n : ℕ) : ℝ[X] := ∏ j ∈ Finset.Icc 2 (n - 2), (tVar n + C (j : ℝ))

theorem polyP_eq_polyA {n : ℕ} (hn : 3 ≤ n) :
    polyP n = (tVar n + 1) * (tVar n + C ((n : ℝ) - 1)) * polyA n := by
  have h1 : Finset.Icc 1 (n - 1) = insert 1 (insert (n - 1) (Finset.Icc 2 (n - 2))) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [polyP, h1, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega), polyA,
    Nat.cast_sub (by omega)]
  simp [mul_assoc]

theorem quotT_eq {n : ℕ} (hn : 3 ≤ n) :
    quotT n = C (n : ℝ) * uVar n * (tVar n + C ((n : ℝ) - 1)) * polyA n * polyP n :=
  mul_left_cancel₀ (tVar_add_one_ne_zero (by omega : 1 ≤ n)) (by
    rw [quotT_mul (by omega), sq]
    nth_rewrite 1 [polyP_eq_polyA hn]
    ring)

theorem quotU_eq {n : ℕ} (hn : 3 ≤ n) :
    quotU n = -(C (n : ℝ) * tVar n * (tVar n + 1) * polyA n * polyP n) :=
  mul_left_cancel₀ (uVar_add_one_ne_zero (by omega : 1 ≤ n)) (by
    rw [quotU_mul (by omega), sq]
    nth_rewrite 1 [polyP_eq_polyA hn]
    have e : uVar n + 1 = -(tVar n + C ((n : ℝ) - 1)) := by rw [uVar_eq]; simp; ring
    rw [e]; ring)

/-- (1.3) of the written proof. -/
theorem polyR_eq_sum {n : ℕ} (hn : 3 ≤ n) :
    polyR n = C ((n : ℝ) ^ 2 / (4 * (n + 1))) * (X ^ 2 * polyP n ^ 2)
      + C ((n : ℝ) * (7 * n + 8) / (4 * (n + 1))) * polyP n ^ 2
      + C ((n : ℝ) * (n - 1) * (n - 2)) * (polyP n * polyA n) := by
  refine Polynomial.funext fun x => ?_
  have hP := congrArg (eval x) (polyP_eq_polyA hn)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [polyR_def, quotT_eq hn, quotU_eq hn]
  simp only [eval_neg, eval_add, eval_mul, eval_C, eval_pow, tVar_eval, uVar_eval, eval_X,
    eval_one] at hP ⊢
  rw [hP]
  field_simp
  ring

/-- The constant coefficient of `q_n` in (1.2) of the written proof. -/
def quarticC (n : ℕ) : ℝ :=
  (n : ℝ) ^ 4 / (16 * (n + 1)) - n ^ 2 * (n - 1) / (4 * (n + 1)) + n ^ 3 / 2 - n ^ 2

/-- The coefficient of `x²` of `q_n` in (1.2) of the written proof. -/
def quarticB (n : ℕ) : ℝ :=
  (n : ℝ) ^ 3 / 2 - n ^ 4 / (8 * (n + 1)) + n ^ 2 * (n - 1) / (4 * (n + 1))

/-- The coefficient of `x⁴` of `q_n` in (1.2) of the written proof. -/
def quarticA (n : ℕ) : ℝ := (n : ℝ) ^ 4 / (16 * (n + 1))

/-- (1.2) of the written proof. -/
theorem polyR_eval_eq {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    (polyR n).eval x = (polyP n).eval x * (polyA n).eval x *
      (quarticA n * x ^ 4 + quarticB n * x ^ 2 + quarticC n) := by
  have hP := congrArg (eval x) (polyP_eq_polyA hn)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [polyR_eq_sum hn, quarticA, quarticB, quarticC]
  simp only [eval_add, eval_mul, eval_C, eval_pow, tVar_eval, eval_X, eval_one] at hP ⊢
  rw [hP]
  field_simp
  ring

theorem quartic_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < quarticA n ∧ 0 < quarticB n ∧ 0 < quarticC n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨by unfold quarticA; positivity, ?_, ?_⟩
  · have : quarticB n = (n ^ 2 * (3 * n ^ 2 + 6 * n - 2)) / (8 * (n + 1)) := by
      unfold quarticB; field_simp; ring
    rw [this]
    have : 0 < 3 * (n : ℝ) ^ 2 + 6 * n - 2 := by nlinarith
    positivity
  · have : quarticC n = (n ^ 2 * (n ^ 2 + 8 * n * (n - 2) + 4 * n - 12)) / (16 * (n + 1)) := by
      unfold quarticC; field_simp; ring
    rw [this]
    have : 0 < (n : ℝ) ^ 2 + 8 * n * (n - 2) + 4 * n - 12 := by nlinarith
    positivity

end SharpCriticalDimensionsStringResidues
