/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.Crossing
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.List.GetD

/-!
# The exact computation at small levels

In a rational dimension `d` the coefficients of a polynomial in the monic Gegenbauer basis are kept as
a list of rational numbers. Multiplication by `x + c` acts on this list through the recurrence, so the
coefficients of `P_n`, `R_n` and `S_n` for `n ≥ 3`, up to a common positive factor, come from the linear factors.
Lean's kernel then reads off their signs in two rational dimensions, 4 and one just above the critical
dimension, and `crossing` gives the critical dimension between them.
-/

@[expose] public section

namespace SharpCriticalDimensionsStringResidues

open Polynomial

/-- The recurrence coefficient `recCoeff d J` in rational arithmetic. -/
def recQ (d : ℚ) (J : ℕ) : ℚ :=
  if J = 0 then 1 / (d - 1)
  else ((J : ℚ) + 1) * ((J : ℚ) + d - 3) / ((2 * (J : ℚ) + d - 3) * (2 * (J : ℚ) + d - 1))

/-- Multiplication by `x + c` on the list of coefficients of the spins `J, J + 1, …`, where `w` is the
coefficient of spin `J - 1`. -/
def mulLin (d c : ℚ) : ℕ → ℚ → List ℚ → List ℚ
  | _, w, [] => [w]
  | J, w, v :: l => (w + c * v + recQ d J * l.headD 0) :: mulLin d c (J + 1) v l

/-- The sum of two lists of coefficients. -/
def addList : List ℚ → List ℚ → List ℚ
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: l' => (a + b) :: addList l l'

/-- Multiplication by `x²`. -/
def mulSq (d : ℚ) (l : List ℚ) : List ℚ := mulLin d 0 0 0 (mulLin d 0 0 0 l)

/-- The coefficients of `∏ (x + 2 j / n - 1) · p` over the `j` in a list. -/
def mulFactors (d : ℚ) (n : ℕ) (l : List ℚ) : List ℕ → List ℚ
  | [] => l
  | j :: js => mulFactors d n (mulLin d (2 * (j : ℚ) / n - 1) 0 0 l) js

/-- The coefficients of `P_n A_n q_n`, up to a common positive factor. -/
def listR (d : ℚ) (n : ℕ) : List ℚ :=
  let l := mulFactors d n (mulFactors d n [1] (List.range' 1 (n - 1))) (List.range' 2 (n - 3))
  addList (mulSq d (addList ((mulSq d l).map (((n : ℚ) ^ 4 / (16 * (n + 1))) * ·))
      (l.map (((n : ℚ) ^ 3 / 2 - n ^ 4 / (8 * (n + 1)) + n ^ 2 * (n - 1) / (4 * (n + 1))) * ·))))
    (l.map (((n : ℚ) ^ 4 / (16 * (n + 1)) - n ^ 2 * (n - 1) / (4 * (n + 1)) + n ^ 3 / 2 - n ^ 2) * ·))

/-- Multiplication by `x² + 3`. -/
def listS (d : ℚ) (l : List ℚ) : List ℚ := addList (mulSq d l) (l.map (3 * ·))

/-- For `n ≥ 3`, the coefficients of `f_n` in the monic Gegenbauer basis, up to a common positive factor. -/
def familyList (d : ℚ) (n : ℕ) : Family → List ℚ
  | .P => mulFactors d n [1] (List.range' 1 (n - 1))
  | .R => listR d n
  | .S => listS d (listR d n)

/-- All entries at the positions `J ≡ N (mod 2)`, `J₀ ≤ J ≤ N`, are positive. -/
def positiveFrom (l : List ℚ) (J₀ N : ℕ) : Bool :=
  (List.range (N + 1)).all fun J => decide (J < J₀) || decide (J % 2 ≠ N % 2) ||
    decide (0 < l.getD J 0)

/-- The test at one level: in dimension 4 all allowed coefficients are positive, and in dimension `b`
the lowest one is negative and the others are positive. -/
def smallCheck (f : Family) (n : ℕ) (b : ℚ) : Bool :=
  decide (4 < b) && positiveFrom (familyList 4 n f) 0 (topIndex f n) &&
    (let l := familyList b n f
     positiveFrom l (topIndex f n % 2 + 1) (topIndex f n) && decide (l.getD (topIndex f n % 2) 0 < 0))

/-! ## Correctness -/

/-- The list `l` holds the coefficients of `p` in dimension `d`. -/
def Holds (d : ℚ) (l : List ℚ) (p : ℝ[X]) : Prop :=
  ∀ J, monicCoeff (d : ℝ) J p = ((l.getD J 0 : ℚ) : ℝ)

theorem recQ_cast (d : ℚ) (J : ℕ) : ((recQ d J : ℚ) : ℝ) = recCoeff d J := by
  unfold recQ recCoeff
  split_ifs <;> push_cast <;> rfl

theorem mulLin_getD (d c : ℚ) (l : List ℚ) : ∀ (J : ℕ) (w : ℚ) (i : ℕ),
    (mulLin d c J w l).getD i 0 = (if i = 0 then w else l.getD (i - 1) 0) + c * l.getD i 0
      + recQ d (J + i) * l.getD (i + 1) 0 := by
  induction l with
  | nil => intro J w i; rcases i with _ | i <;> simp [mulLin]
  | cons v l ih =>
    intro J w i
    rcases i with _ | i
    · cases l <;> simp [mulLin]
    · rw [mulLin, List.getD_cons_succ, ih, show J + 1 + i = J + (i + 1) by omega]
      rcases i with _ | i <;> simp

theorem Holds.mulLin {d : ℚ} {l : List ℚ} {p : ℝ[X]} (h : Holds d l p) (c : ℚ) :
    Holds d (mulLin d c 0 0 l) ((X + C (c : ℝ)) * p) := by
  intro J
  rw [mulLin_getD, add_mul, map_add, monicCoeff_C_mul]
  rcases J with _ | J
  · rw [monicCoeff_X_mul_zero, h, h]
    push_cast
    rw [recQ_cast]
    simp
    ring
  · rw [monicCoeff_X_mul_succ, h, h, h]
    push_cast
    rw [recQ_cast]
    simp
    ring

theorem Holds.mulSq {d : ℚ} {l : List ℚ} {p : ℝ[X]} (h : Holds d l p) :
    Holds d (mulSq d l) (X ^ 2 * p) := by
  have := (h.mulLin 0).mulLin 0
  simp only [Rat.cast_zero, C_0, add_zero, ← mul_assoc, ← pow_two] at this
  exact this

theorem addList_getD (l l' : List ℚ) : ∀ J, (addList l l').getD J 0 = l.getD J 0 + l'.getD J 0 := by
  induction l generalizing l' with
  | nil => intro J; simp [addList]
  | cons a l ih =>
    intro J
    cases l' with
    | nil => simp [addList]
    | cons b l' =>
      rcases J with _ | J
      · simp [addList]
      · simp only [addList, List.getD_cons_succ, ih]

theorem Holds.add {d : ℚ} {l l' : List ℚ} {p p' : ℝ[X]} (h : Holds d l p) (h' : Holds d l' p') :
    Holds d (addList l l') (p + p') := fun J => by
  rw [map_add, h, h', addList_getD]; push_cast; rfl

theorem Holds.smul {d : ℚ} {l : List ℚ} {p : ℝ[X]} (h : Holds d l p) (a : ℚ) :
    Holds d (l.map (a * ·)) (C (a : ℝ) * p) := fun J => by
  have e : (l.map (a * ·)).getD J 0 = a * l.getD J 0 := by
    rw [show (0 : ℚ) = a * 0 by ring, List.getD_map, mul_zero]
  rw [monicCoeff_C_mul, h, e]; push_cast; rfl

theorem holds_one (d : ℚ) : Holds d [1] 1 := fun J => by
  have h : (1 : ℝ[X]) = monicHarmonic d 0 := rfl
  rw [h, monicCoeff_self]
  rcases J with _ | J <;> simp

theorem Holds.mulFactors {d : ℚ} {n : ℕ} (hn : 1 ≤ n) (js : List ℕ) : ∀ {l : List ℚ} {p : ℝ[X]},
    Holds d l p → ∃ a : ℝ, 0 < a ∧
      Holds d (mulFactors d n l js) (C a * ((js.map fun j : ℕ => tVar n + C (j : ℝ)).prod * p)) := by
  induction js with
  | nil => intro l p h; exact ⟨1, one_pos, by simpa [SharpCriticalDimensionsStringResidues.mulFactors] using h⟩
  | cons j js ih =>
    intro l p h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨a, ha, h1⟩ := ih (h.mulLin (2 * (j : ℚ) / n - 1))
    refine ⟨a * (2 / n), by positivity, ?_⟩
    rw [SharpCriticalDimensionsStringResidues.mulFactors]
    have e : X + C (((2 * (j : ℚ) / n - 1 : ℚ)) : ℝ) = C (2 / (n : ℝ)) * (tVar n + C (j : ℝ)) := by
      refine Polynomial.funext fun x => ?_
      simp only [eval_add, eval_X, eval_C, eval_mul, tVar_eval]
      push_cast
      field_simp
      ring
    rw [e] at h1
    rw [List.map_cons, List.prod_cons, C_mul]
    refine (congrArg (Holds d _) ?_).mp h1
    ring

theorem prod_range'_eq (n a m : ℕ) : ((List.range' a m).map fun j : ℕ => tVar n + C (j : ℝ)).prod =
    ∏ j ∈ Finset.Ico a (a + m), (tVar n + C (j : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range'_concat, List.map_append, List.prod_append, ih, ← add_assoc,
      Finset.prod_Ico_succ_top (by omega)]
    simp

theorem polyR_eq_quartic {n : ℕ} (hn : 3 ≤ n) : polyR n = X ^ 2 * (C (quarticA n) *
    (X ^ 2 * (polyP n * polyA n)) + C (quarticB n) * (polyP n * polyA n)) +
      C (quarticC n) * (polyP n * polyA n) :=
  Polynomial.funext fun x => by
    rw [polyR_eval_eq hn]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    ring

theorem familyList_holds {d : ℚ} {n : ℕ} (hn : 3 ≤ n) (f : Family) :
    ∃ a : ℝ, 0 < a ∧ Holds d (familyList d n f) (C a * residuePoly f n) := by
  have hP : ((List.range' 1 (n - 1)).map fun j : ℕ => tVar n + C (j : ℝ)).prod = polyP n := by
    rw [prod_range'_eq, polyP]
    exact Finset.prod_congr (by ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)
      fun _ _ => rfl
  have hA : ((List.range' 2 (n - 3)).map fun j : ℕ => tVar n + C (j : ℝ)).prod = polyA n := by
    rw [prod_range'_eq, polyA]
    exact Finset.prod_congr (by ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)
      fun _ _ => rfl
  obtain ⟨a, ha, h1⟩ := (holds_one d).mulFactors (show 1 ≤ n by omega) (List.range' 1 (n - 1))
  rw [hP, mul_one] at h1
  have hR : ∃ a : ℝ, 0 < a ∧ Holds d (listR d n) (C a * polyR n) := by
    obtain ⟨b, hb, h2⟩ := h1.mulFactors (show 1 ≤ n by omega) (List.range' 2 (n - 3))
    rw [hA] at h2
    refine ⟨b * a, by positivity, ?_⟩
    refine (congrArg (Holds d _) ?_).mp
      (((h2.mulSq.smul _).add (h2.smul _)).mulSq.add (h2.smul _))
    rw [polyR_eq_quartic hn, quarticA, quarticB, quarticC, C_mul]
    push_cast
    ring
  cases f
  · exact ⟨a, ha, h1⟩
  · exact hR
  · obtain ⟨b, hb, h2⟩ := hR
    refine ⟨b, hb, (congrArg (Holds d _) ?_).mp (h2.mulSq.add (h2.smul 3))⟩
    simp only [residuePoly, polyS]
    have : (C ((3 : ℚ) : ℝ) : ℝ[X]) = 3 := by rw [Rat.cast_ofNat]; rfl
    rw [this]
    ring

theorem positiveFrom_spec {l : List ℚ} {J₀ N : ℕ} (h : positiveFrom l J₀ N = true) {J : ℕ}
    (h0 : J₀ ≤ J) (hN : J ≤ N) (hp : J % 2 = N % 2) : 0 < l.getD J 0 := by
  rw [positiveFrom, List.all_eq_true] at h
  have := h J (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with (h1 | h1) | h1
  · omega
  · exact absurd hp h1
  · exact h1

theorem small_level_of_check {f : Family} {n : ℕ} (h3 : 3 ≤ n) (b : ℚ)
    (h : smallCheck f n b = true) : ∃ d : ℝ, criticalDimension f n = (d : EReal) ∧ 3 < d ∧
      spinCoeff d (residuePoly f n) (lowestIndex f n) = 0 ∧
      (∀ D : ℝ, 3 < D → D < d → 0 < spinCoeff D (residuePoly f n) (lowestIndex f n)) ∧
      (∀ J : ℕ, IsAllowed f n J → J ≠ lowestIndex f n → 0 < spinCoeff d (residuePoly f n) J) := by
  have hn : 1 ≤ n := by omega
  simp only [smallCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h4, h5⟩, h6, h7⟩ := h
  have hsign : ∀ (d : ℚ) (J : ℕ), (0 < monicResidue f n d J ↔ 0 < (familyList d n f).getD J 0) ∧
      (monicResidue f n d J < 0 ↔ (familyList d n f).getD J 0 < 0) := by
    intro d J
    obtain ⟨a, ha, h8⟩ := familyList_holds (d := d) h3 f
    have h9 := h8 J
    rw [monicCoeff_C_mul] at h9
    change a * monicResidue f n d J = _ at h9
    constructor
    · rw [← Rat.cast_pos (K := ℝ), ← h9, mul_pos_iff_of_pos_left ha]
    · rw [← Rat.cast_lt_zero (K := ℝ), ← h9]
      exact ⟨fun h => mul_neg_of_pos_of_neg ha h, fun h => by
        by_contra hc
        exact h.not_ge (mul_nonneg ha.le (not_lt.1 hc))⟩
  have htop : 2 ≤ topIndex f n := by cases f <;> simp only [topIndex] <;> omega
  have he := lowestIndex_eq f n
  have hle : lowestIndex f n ≤ topIndex f n := by omega
  have hb : (4 : ℝ) < b := by exact_mod_cast h4
  obtain ⟨d, hd1, -, hd2, hd3, hd4, hd5, -⟩ := crossing f hn htop (a := 4) (b := (b : ℝ))
    (by norm_num) hb
    (by
      have := (hsign 4 (lowestIndex f n)).1.2 (positiveFrom_spec h5 (Nat.zero_le _) hle (by omega))
      simpa using this)
    ((hsign b _).2.2 (by rw [he]; exact h7))
    (fun D h8 h9 _ J hJ hJe => monicResidue_pos_of_le f hn (by linarith) h9
      (J₀ := lowestIndex f n + 1)
      (by have := (isAllowed_iff f n J).1 hJ; omega) hJ fun i hi hia => by
        have hia' := (isAllowed_iff f n i).1 hia
        exact (hsign b i).1.2 (positiveFrom_spec h6 (by omega) hia'.1 hia'.2))
  exact ⟨d, hd2, by linarith, hd4, fun D h8 h9 => (hd3 D h8).2 h9 _
    ((isAllowed_iff f n _).2 ⟨hle, by omega⟩), hd5⟩

end SharpCriticalDimensionsStringResidues
