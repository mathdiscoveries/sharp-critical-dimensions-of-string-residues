/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.Descent
public import SharpCriticalDimensionsStringResidues.Residues
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.Compact

/-!
# From the sign of the lowest coefficient to the critical dimension

For `n ≥ 1` the coefficients of `f_n` in the monic Gegenbauer basis are continuous in the dimension `D ≥ 3`, they
vanish at the indices that are not allowed, and positivity in one dimension passes to all lower dimensions greater than 3. The theorem `crossing`
is Step 2 of the written proof for one family at one level `n ≥ 1` with `deg f_n ≥ 2`, and for an interval `[a, b]`
with `3 < a < b`. Suppose that the lowest allowed coefficient is positive in `a` and negative in `b`, and that all
other allowed coefficients are positive at every point of `[a, b]` where the lowest one is nonnegative. Then the
critical dimension `d` lies strictly between `a` and `b`, the lowest coefficient is zero at `d` and negative on
`(d, b]`, and the other allowed coefficients are positive at `d`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial Filter Topology

/-- The degree of the residue polynomial `f_n` for `n ≥ 1`. -/
def topIndex : Family → ℕ → ℕ
  | .P, n => n - 1
  | .R, n => 2 * n
  | .S, n => 2 * n + 2

theorem isAllowed_iff (f : Family) (n J : ℕ) :
    IsAllowed f n J ↔ J ≤ topIndex f n ∧ J % 2 = topIndex f n % 2 := by
  cases f <;> simp only [IsAllowed, topIndex] <;> omega

theorem lowestIndex_eq (f : Family) (n : ℕ) : lowestIndex f n = topIndex f n % 2 := by
  cases f <;> simp only [lowestIndex, topIndex] <;> omega

theorem residuePoly_natDegree (f : Family) {n : ℕ} (hn : 1 ≤ n) :
    (residuePoly f n).natDegree = topIndex f n := by
  cases f
  · exact polyP_natDegree hn
  · exact polyR_natDegree hn
  · exact polyS_natDegree hn

theorem residuePoly_eval_neg (f : Family) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (residuePoly f n).eval (-x) = (-1) ^ topIndex f n * (residuePoly f n).eval x := by
  cases f
  · exact polyP_eval_neg hn x
  · simp only [residuePoly, topIndex]
    rw [polyR_eval_neg hn, (even_two_mul n).neg_one_pow, one_mul]
  · simp only [residuePoly, topIndex]
    rw [polyS_eval, polyS_eval, polyR_eval_neg hn, Even.neg_one_pow (by simp [Nat.even_add]),
      one_mul, neg_sq]

theorem coeff_eq_zero_of_parity {p : ℝ[X]} {N : ℕ} (h : ∀ x, p.eval (-x) = (-1) ^ N * p.eval x)
    {k : ℕ} (hk : k % 2 ≠ N % 2) : p.coeff k = 0 := by
  have h1 : p.comp (-X) = C ((-1) ^ N) * p := Polynomial.funext fun x => by simp [h]
  have h2 := congrArg (fun q => coeff q k) h1
  simp only [coeff_C_mul] at h2
  rw [show (-X : ℝ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff] at h2
  rcases Nat.mod_two_eq_zero_or_one k with a | a <;> rcases Nat.mod_two_eq_zero_or_one N with b | b
  · omega
  · rw [(Nat.odd_iff.2 b).neg_one_pow, (Nat.even_iff.2 a).neg_one_pow] at h2; linarith
  · rw [(Nat.even_iff.2 b).neg_one_pow, (Nat.odd_iff.2 a).neg_one_pow] at h2; linarith
  · omega

theorem monicCoeff_eq_sum (d : ℝ) (p : ℝ[X]) (J : ℕ) :
    monicCoeff d J p = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * monicCoeff d J (X ^ k) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow, map_sum]
  exact Finset.sum_congr rfl fun k _ => monicCoeff_C_mul d J _ _

theorem monicCoeff_eq_zero {d : ℝ} (hd : 3 ≤ d) {p : ℝ[X]} {N : ℕ}
    (h : ∀ x, p.eval (-x) = (-1) ^ N * p.eval x) (hN : p.natDegree ≤ N) {J : ℕ}
    (hJ : ¬(J ≤ N ∧ J % 2 = N % 2)) : monicCoeff d J p = 0 := by
  rw [monicCoeff_eq_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_range] at hk
  by_cases hp : k % 2 = N % 2
  · rw [((monicCoeff_X_pow hd k) J).2, mul_zero]
    intro q hq
    exact hJ ⟨by omega, by omega⟩
  · rw [coeff_eq_zero_of_parity h hp, zero_mul]

theorem continuousOn_monicCoeff_X_pow (J k : ℕ) :
    ContinuousOn (fun d : ℝ => monicCoeff d J (X ^ k)) (Set.Ici 3) := by
  by_cases h : ∃ q, k = J + 2 * q
  · obtain ⟨q, hq⟩ := h
    have h1 : ContinuousOn (fun d : ℝ => monomialCoeff d J q) (Set.Ici 3) := by
      unfold monomialCoeff
      refine continuousOn_const.div (continuousOn_const.mul ?_) fun d hd => ?_
      · unfold evenRising
        fun_prop
      · have hd' : (3 : ℝ) ≤ d := hd
        have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
        have := evenRising_pos (show 0 < 2 * (J : ℝ) + d - 1 by linarith) q
        positivity
    exact h1.congr fun d hd => ((monicCoeff_X_pow hd k) J).1 q hq
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun d hd =>
      ((monicCoeff_X_pow hd k) J).2 fun q hq => h ⟨q, hq⟩

theorem continuousOn_monicCoeff (p : ℝ[X]) (J : ℕ) :
    ContinuousOn (fun d : ℝ => monicCoeff d J p) (Set.Ici 3) := by
  have h : (fun d : ℝ => monicCoeff d J p) = fun d =>
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * monicCoeff d J (X ^ k) :=
    funext fun d => monicCoeff_eq_sum d p J
  rw [h]
  exact continuousOn_finsetSum _ fun k _ =>
    continuousOn_const.mul (continuousOn_monicCoeff_X_pow J k)

theorem connCoeff_pos {d' d : ℝ} (hd' : 3 ≤ d') (h : d' < d) (m q : ℕ) :
    0 < connCoeff d' d m q := by
  rcases q with _ | q
  · rw [connCoeff_zero]; exact zero_lt_one
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h1 := evenRising_pos (show 0 < d' - 1 + 2 * (m : ℝ) by linarith) (q + 1)
  have h2 := evenRising_pos
    (show 0 < d - 3 + 2 * (m : ℝ) + 2 * ((q + 1 : ℕ) : ℝ) by push_cast; linarith) (q + 1)
  have h3 := facRatio_pos m (2 * (q + 1))
  have h4 := evenRising_pos (sub_pos.2 h) (q + 1)
  unfold connCoeff
  positivity

/-- The coefficients of `f_n` in the monic basis. -/
def monicResidue (f : Family) (n : ℕ) (D : ℝ) (J : ℕ) : ℝ := monicCoeff D J (residuePoly f n)

theorem monicResidue_eq_zero (f : Family) {n : ℕ} (hn : 1 ≤ n) {D : ℝ} (hD : 3 ≤ D) {J : ℕ}
    (hJ : ¬ IsAllowed f n J) : monicResidue f n D J = 0 :=
  monicCoeff_eq_zero hD (residuePoly_eval_neg f hn) (residuePoly_natDegree f hn).le
    (by rwa [isAllowed_iff] at hJ)

theorem isPositiveIn_iff (f : Family) (n : ℕ) {D : ℝ} (hD : 3 < D) :
    IsPositiveIn f n D ↔ ∀ J, IsAllowed f n J → 0 < monicResidue f n D J :=
  forall₂_congr fun J _ => spinCoeff_pos_iff hD _ J

theorem monicResidue_descent (f : Family) {n : ℕ} (hn : 1 ≤ n) {d' d : ℝ} (hd' : 3 ≤ d')
    (h : d' ≤ d) (J : ℕ) : monicResidue f n d' J = ∑ i ∈ Finset.range (topIndex f n + 1),
      monicResidue f n d i * monicCoeff d' J (monicHarmonic d i) :=
  monicCoeff_descent d' d _ J _ fun j hj => monicResidue_eq_zero f hn (hd'.trans h) fun ha => by
    rw [isAllowed_iff] at ha
    rw [Finset.mem_range] at hj
    omega

theorem monicCoeff_monicHarmonic_eq_zero {d' d : ℝ} (hd' : 3 ≤ d') (h : d' ≤ d) {i J : ℕ}
    (hi : i < J) : monicCoeff d' J (monicHarmonic d i) = 0 :=
  (monicCoeff_monicHarmonic hd' h i J).2 fun q hq => by omega

/-- (M2) of the written proof, in the monic basis. -/
theorem monicResidue_pos_of_le (f : Family) {n : ℕ} (hn : 1 ≤ n) {d' d : ℝ} (hd' : 3 ≤ d')
    (h : d' ≤ d) {J₀ J : ℕ} (hJ₀ : J₀ ≤ J) (hJ : IsAllowed f n J)
    (hp : ∀ i, J₀ ≤ i → IsAllowed f n i → 0 < monicResidue f n d i) :
    0 < monicResidue f n d' J := by
  rw [monicResidue_descent f hn hd' h]
  have hJ' := hJ
  rw [isAllowed_iff] at hJ'
  refine Finset.sum_pos' (fun i _ => ?_) ⟨J, Finset.mem_range.2 (by omega), ?_⟩
  · rcases lt_or_ge i J with hi | hi
    · rw [monicCoeff_monicHarmonic_eq_zero hd' h hi, mul_zero]
    · refine mul_nonneg ?_ (monicCoeff_monicHarmonic_nonneg hd' h i J)
      by_cases ha : IsAllowed f n i
      · exact (hp i (hJ₀.trans hi) ha).le
      · exact (monicResidue_eq_zero f hn (hd'.trans h) ha).ge
  · rw [(monicCoeff_monicHarmonic hd' h J J).1 0 rfl, connCoeff_zero, mul_one]
    exact hp J hJ₀ hJ

/-- (M1) of the written proof. -/
theorem isPositiveIn_of_le (f : Family) {n : ℕ} (hn : 1 ≤ n) {d' d : ℝ} (hd' : 3 < d')
    (h : d' ≤ d) (hp : IsPositiveIn f n d) : IsPositiveIn f n d' := by
  rw [isPositiveIn_iff f n (hd'.trans_le h)] at hp
  rw [isPositiveIn_iff f n hd']
  exact fun J hJ => monicResidue_pos_of_le f hn hd'.le h (Nat.zero_le J) hJ fun i _ => hp i

/-- The strict form of descent that Step 2 uses for uniqueness of the zero. -/
theorem monicResidue_lowest_pos (f : Family) {n : ℕ} (hn : 1 ≤ n) (h2 : 2 ≤ topIndex f n)
    {d' d : ℝ} (hd' : 3 ≤ d') (h : d' < d) (h0 : 0 ≤ monicResidue f n d (lowestIndex f n))
    (hp : ∀ i, IsAllowed f n i → i ≠ lowestIndex f n → 0 < monicResidue f n d i) :
    0 < monicResidue f n d' (lowestIndex f n) := by
  have hall : ∀ i, 0 ≤ monicResidue f n d i := fun i => by
    by_cases ha : IsAllowed f n i
    · by_cases he : i = lowestIndex f n
      · rw [he]; exact h0
      · exact (hp i ha he).le
    · exact (monicResidue_eq_zero f hn (hd'.trans h.le) ha).ge
  rw [monicResidue_descent f hn hd' h.le]
  have he := lowestIndex_eq f n
  refine Finset.sum_pos' (fun i _ => mul_nonneg (hall i)
    (monicCoeff_monicHarmonic_nonneg hd' h.le i _)) ⟨topIndex f n, by simp, ?_⟩
  refine mul_pos (hp _ ((isAllowed_iff f n _).2 ⟨le_rfl, rfl⟩) (by omega)) ?_
  rw [(monicCoeff_monicHarmonic hd' h.le (topIndex f n) (lowestIndex f n)).1 (topIndex f n / 2)
    (by omega)]
  exact connCoeff_pos hd' h _ _

theorem criticalDimension_eq (f : Family) (n : ℕ) {d : ℝ} (hd : 3 < d)
    (h : ∀ D : ℝ, 3 < D → (IsPositiveIn f n D ↔ D < d)) : criticalDimension f n = (d : EReal) := by
  refine le_antisymm (iSup₂_le fun D hD => ?_) (le_of_forall_lt fun c hc => ?_)
  · rcases hD with rfl | ⟨h3, hp⟩
    · exact_mod_cast hd.le
    · exact_mod_cast ((h D h3).1 hp).le
  · obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    have hr2' : r < d := by exact_mod_cast hr2
    have h3 : 3 < max r ((3 + d) / 2) := lt_max_of_lt_right (by linarith)
    refine hr1.trans_le ((EReal.coe_le_coe_iff.2 (le_max_left r ((3 + d) / 2))).trans ?_)
    exact le_iSup₂_of_le (max r ((3 + d) / 2))
      (Or.inr ⟨h3, (h _ h3).2 (max_lt hr2' (by linarith))⟩) le_rfl

/-- Step 2 of the written proof, for one family at one level and any interval `[a, b]`. -/
theorem crossing (f : Family) {n : ℕ} (hn : 1 ≤ n) (h2 : 2 ≤ topIndex f n) {a b : ℝ} (ha : 3 < a)
    (hab : a < b) (hpos : 0 < monicResidue f n a (lowestIndex f n))
    (hneg : monicResidue f n b (lowestIndex f n) < 0)
    (himp : ∀ D : ℝ, a ≤ D → D ≤ b → 0 ≤ monicResidue f n D (lowestIndex f n) →
      ∀ J, IsAllowed f n J → J ≠ lowestIndex f n → 0 < monicResidue f n D J) :
    ∃ d : ℝ, a < d ∧ d < b ∧ criticalDimension f n = (d : EReal) ∧
      (∀ D : ℝ, 3 < D → (IsPositiveIn f n D ↔ D < d)) ∧
      spinCoeff d (residuePoly f n) (lowestIndex f n) = 0 ∧
      (∀ J : ℕ, IsAllowed f n J → J ≠ lowestIndex f n → 0 < spinCoeff d (residuePoly f n) J) ∧
      (∀ D : ℝ, d < D → D ≤ b → spinCoeff D (residuePoly f n) (lowestIndex f n) < 0) := by
  set g : ℝ → ℝ := fun D => monicResidue f n D (lowestIndex f n) with hg
  have hgc : ContinuousOn g (Set.Icc a b) :=
    (continuousOn_monicCoeff _ _).mono fun D hD => (ha.le.trans hD.1 : (3 : ℝ) ≤ D)
  obtain ⟨d, hd, hd0⟩ : (0 : ℝ) ∈ g '' Set.Icc a b :=
    intermediate_value_Icc' hab.le hgc ⟨hneg.le, hpos.le⟩
  have had : a < d := lt_of_le_of_ne hd.1 fun h => by rw [← h] at hd0; exact hpos.ne' hd0
  have hdb : d < b := lt_of_le_of_ne hd.2 fun h => by rw [h] at hd0; exact hneg.ne hd0
  have h3 : 3 < d := ha.trans had
  have hdg : monicResidue f n d (lowestIndex f n) = 0 := hd0
  have hoth := himp d hd.1 hd.2 hdg.ge
  have hafter : ∀ D : ℝ, d < D → D ≤ b → monicResidue f n D (lowestIndex f n) < 0 := by
    intro D h1 h4
    by_contra hc
    rw [not_lt] at hc
    exact (monicResidue_lowest_pos f hn h2 h3.le h1 hc
      (himp D (had.trans h1).le h4 hc)).ne' hdg
  have hiff : ∀ D : ℝ, 3 < D → (IsPositiveIn f n D ↔ D < d) := by
    intro D hD
    constructor
    · intro hp
      by_contra hc
      rw [not_lt] at hc
      have := (isPositiveIn_iff f n h3).1 (isPositiveIn_of_le f hn h3 hc hp) (lowestIndex f n)
        ((isAllowed_iff f n _).2 (by rw [lowestIndex_eq]; omega))
      exact this.ne' hdg
    · intro hDd
      rw [isPositiveIn_iff f n hD]
      intro J hJ
      by_cases he : J = lowestIndex f n
      · rw [he]
        exact monicResidue_lowest_pos f hn h2 hD.le hDd hdg.ge hoth
      · have hJ' := (isAllowed_iff f n J).1 hJ
        have he' := lowestIndex_eq f n
        refine monicResidue_pos_of_le f hn hD.le hDd.le (le_refl J) hJ fun i hi hia => ?_
        exact hoth i hia (by omega)
  refine ⟨d, had, hdb, criticalDimension_eq f n h3 hiff, hiff,
    (spinCoeff_eq_zero_iff h3 _ _).2 hdg, fun J hJ he => (spinCoeff_pos_iff h3 _ _).2 (hoth J hJ he),
    fun D h1 h4 => (spinCoeff_neg_iff (h3.trans h1) _ _).2 (hafter D h1 h4)⟩

end SharpCriticalDimensionsStringResidues
