/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.MainLevel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# The compared theorems on large levels and on the last exceptional level

Everything here is deduced from `main_level`, which treats one family at one large level: one `n₀` for the three
families in part (a), parts (b), (c) and (d) (Steps 3 to 5 of the written proof), and the comparison of the last
exceptional level of `P_n` with `e^(γ (D - 2) / 2)`.
-/

@[expose] public section

noncomputable section

namespace SharpCriticalDimensionsStringResidues

open Polynomial Filter Topology Asymptotics

theorem rate_ge_one (f : Family) : 1 ≤ rate f := by cases f <;> norm_num [rate]

theorem tendsto_log_nat : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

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
  have key : ∀ f : Family, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ n ∧ ∃ d : ℝ,
      criticalDimension f n = (d : EReal) ∧ 3 < d ∧ d ≤ 2 * rate f * Real.log n + 6 ∧
      (∀ D : ℝ, 3 < D → (IsPositiveIn f n D ↔ D < d)) ∧
      spinCoeff d (residuePoly f n) (lowestIndex f n) = 0 ∧
      (∀ J : ℕ, IsAllowed f n J → J ≠ lowestIndex f n → 0 < spinCoeff d (residuePoly f n) J) ∧
      (∀ D : ℝ, d < D → D ≤ 2 * rate f * Real.log n + 6 →
        spinCoeff D (residuePoly f n) (lowestIndex f n) < 0) := by
    intro f
    obtain ⟨B, hB⟩ := main_level f
    obtain ⟨n₀, h⟩ := eventually_atTop.1 (hB.and (eventually_ge_atTop 1))
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨⟨d, h1, h2, h3, h4, h5, h6, h7, -⟩, h8⟩ := h n hn
    exact ⟨h8, d, h1, h2, h3, h4, h5, h6, h7⟩
  choose N hN using key
  refine ⟨max (N .P) (max (N .R) (N .S)), fun f n hn => ?_⟩
  have hf : N f ≤ n := by cases f <;> omega
  obtain ⟨h1n, d, h1, h2, h3, h4, h5, h6, h7⟩ := hN f n hf
  refine ⟨d, h1, h2, h3, h4, h5, h6, fun D hD hD' h0 => ?_, h7⟩
  rcases lt_trichotomy D d with h | h | h
  · have := (h4 D hD).2 h (lowestIndex f n) ((isAllowed_iff f n _).2 (by rw [lowestIndex_eq]; omega))
    exact absurd h0 this.ne'
  · exact h
  · exact absurd h0 (h7 D h hD').ne

/-- Part (b), for each family `f` with `k = k(f)`: as `n → ∞`,
`D_f(n) = 2 k (log n + γ) + 2 + 2 (ζ(2) + ζ(3)) / log n + O(1 / (log n)²)`. The values `ζ(2)` and
`ζ(3)` are real, and `re` only turns them into real numbers. By part (a) the critical dimension is a
real number for all large `n`, and `toReal` gives it as such. -/
theorem critical_dimension_expansion (f : Family) :
    (fun n : ℕ => (criticalDimension f n).toReal -
        (2 * rate f * (Real.log n + Real.eulerMascheroniConstant) + 2
          + 2 * ((riemannZeta 2).re + (riemannZeta 3).re) / Real.log n))
      =O[atTop] fun n : ℕ => 1 / Real.log n ^ 2 := by
  obtain ⟨B, hB⟩ := main_level f
  refine IsBigO.of_bound B (hB.mono fun n hn => ?_)
  obtain ⟨d, h1, -, -, -, -, -, -, h8⟩ := hn
  rw [h1, EReal.toReal_coe, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ 1 / Real.log n ^ 2), mul_one_div]
  exact h8

theorem criticalDimension_sub_tendsto (f : Family) :
    Tendsto (fun n : ℕ => (criticalDimension f n).toReal -
      (2 * rate f * (Real.log n + Real.eulerMascheroniConstant) + 2)) atTop (𝓝 0) := by
  have h1 := (critical_dimension_expansion f).trans_tendsto
    (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_nat))
  have h2 : Tendsto (fun n : ℕ => 2 * ((riemannZeta 2).re + (riemannZeta 3).re) / Real.log n)
    atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_log_nat
  have h3 := h1.add h2
  rw [add_zero] at h3
  exact h3.congr fun n => by ring

/-- The two leading terms in part (b): as `n → ∞`, `D_P(n) = 2 log n + 2 + 2 γ + o(1)`, and `D_R(n)`
and `D_S(n)` are both `4 log n + 2 + 4 γ + o(1)`. -/
theorem critical_dimension_leading_terms :
    Tendsto (fun n : ℕ => (criticalDimension .P n).toReal -
      (2 * Real.log n + 2 + 2 * Real.eulerMascheroniConstant)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (criticalDimension .R n).toReal -
      (4 * Real.log n + 2 + 4 * Real.eulerMascheroniConstant)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (criticalDimension .S n).toReal -
      (4 * Real.log n + 2 + 4 * Real.eulerMascheroniConstant)) atTop (𝓝 0) := by
  refine ⟨(criticalDimension_sub_tendsto .P).congr fun n => ?_,
    (criticalDimension_sub_tendsto .R).congr fun n => ?_,
    (criticalDimension_sub_tendsto .S).congr fun n => ?_⟩ <;> simp only [rate] <;> ring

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
  refine ⟨fun f n => (criticalDimension f n).toReal, fun f => ?_, criticalDimension_sub_tendsto⟩
  obtain ⟨n₀, h⟩ := lowest_spin_decides
  refine eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩
  obtain ⟨d, h1, h2, -, h4, h5, h6, -, -⟩ := h f n hn
  beta_reduce
  rw [h1, EReal.toReal_coe]
  exact ⟨h2, h4, h5, h6⟩

/-! ## The first level of the positive tail and the last exceptional level -/

theorem positivityLevel_eq (f : Family) (D : ℝ) {N : ℕ} (h1 : 1 ≤ N)
    (h : ∀ n, N ≤ n → IsPositiveIn f n D) (h' : 1 < N → ¬ IsPositiveIn f (N - 1) D) :
    positivityLevel f D = (N : ℕ∞) := by
  refine le_antisymm (iInf₂_le N ⟨h1, h⟩) (le_iInf₂ fun K hK => ?_)
  by_contra hc
  rw [not_le] at hc
  have hc' : K < N := by exact_mod_cast hc
  exact h' (by omega) (hK.2 (N - 1) (by omega))

/-- `N_f(D)` is attained, once some level bounds all exceptions. -/
theorem positivityLevel_exists (f : Family) (D : ℝ) {K : ℕ} (h : ∀ n, K ≤ n → IsPositiveIn f n D) :
    ∃ N : ℕ, positivityLevel f D = (N : ℕ∞) ∧ 1 ≤ N ∧ (∀ n, N ≤ n → IsPositiveIn f n D) ∧
      (1 < N → ¬ IsPositiveIn f (N - 1) D) := by
  classical
  have hex : ∃ N, 1 ≤ N ∧ ∀ n, N ≤ n → IsPositiveIn f n D :=
    ⟨max 1 K, le_max_left _ _, fun n hn => h n ((le_max_right _ _).trans hn)⟩
  have hs := Nat.find_spec hex
  have hm : 1 < Nat.find hex → ¬ IsPositiveIn f (Nat.find hex - 1) D := fun h1 hp => by
    refine Nat.find_min hex (m := Nat.find hex - 1) (by omega) ⟨by omega, fun n hn => ?_⟩
    rcases Nat.eq_or_lt_of_le hn with he | hl
    · rw [← he]; exact hp
    · exact hs.2 n (by omega)
  exact ⟨_, positivityLevel_eq f D hs.1 hs.2 hm, hs.1, hs.2, hm⟩

theorem eventually_isPositiveIn (f : Family) (D : ℝ) (hD : 3 < D) :
    ∃ K : ℕ, ∀ n, K ≤ n → IsPositiveIn f n D := by
  obtain ⟨n₀, h⟩ := lowest_spin_decides
  have h1 : Tendsto (fun n : ℕ => (criticalDimension f n).toReal) atTop atTop := by
    have h2 := (criticalDimension_sub_tendsto f).add_atTop
      (tendsto_atTop_add_const_right _ 2 ((tendsto_atTop_add_const_right _
        Real.eulerMascheroniConstant tendsto_log_nat).const_mul_atTop
          (show 0 < 2 * rate f by linarith [rate_ge_one f])))
    exact h2.congr fun n => by ring
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((h1.eventually_gt_atTop D).and (eventually_ge_atTop n₀))
  refine ⟨K, fun n hn => ?_⟩
  obtain ⟨h3, h4⟩ := hK n hn
  obtain ⟨d, h5, -, -, h6, -⟩ := h f n h4
  rw [h5, EReal.toReal_coe] at h3
  exact (h6 D hD).2 h3

/-- Part (d), for each family `f` and every real `D > 3`: only finitely many pairs `(n, J)`, with
`n ≥ 1` and `J` allowed at level `n`, have `b_J(f_n; D) ≤ 0`. They all have `n < N_f(D)`. This bound
is optimal: if `N_f(D) > 1`, there is such a pair with `n = N_f(D) - 1`. -/
theorem finitely_many_failures (f : Family) (D : ℝ) (hD : 3 < D) :
    {q : ℕ × ℕ | 1 ≤ q.1 ∧ IsAllowed f q.1 q.2 ∧
      spinCoeff D (residuePoly f q.1) q.2 ≤ 0}.Finite ∧
    ∃ N : ℕ, positivityLevel f D = (N : ℕ∞) ∧
      (∀ n J : ℕ, 1 ≤ n → IsAllowed f n J → spinCoeff D (residuePoly f n) J ≤ 0 → n < N) ∧
      (1 < N → ∃ J : ℕ, IsAllowed f (N - 1) J ∧ spinCoeff D (residuePoly f (N - 1)) J ≤ 0) := by
  obtain ⟨K, hK⟩ := eventually_isPositiveIn f D hD
  obtain ⟨N, h1, h2, h3, h4⟩ := positivityLevel_exists f D hK
  have h5 : ∀ n J : ℕ, 1 ≤ n → IsAllowed f n J → spinCoeff D (residuePoly f n) J ≤ 0 → n < N := by
    intro n J _ hJ hb
    by_contra hc
    exact (h3 n (not_lt.1 hc) J hJ).not_ge hb
  refine ⟨((Finset.range N ×ˢ Finset.range (2 * N + 3)).finite_toSet).subset ?_, N, h1, h5, ?_⟩
  · rintro ⟨n, J⟩ ⟨h6, h7, h8⟩
    have h9 := h5 n J h6 h7 h8
    have h10 := ((isAllowed_iff f n J).1 h7).1
    have h11 : topIndex f n ≤ 2 * n + 2 := by cases f <;> simp only [topIndex] <;> omega
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    omega
  · intro h
    have := h4 h
    simp only [IsPositiveIn, not_forall, not_lt] at this
    obtain ⟨J, hJ, hb⟩ := this
    exact ⟨J, hJ, hb⟩

/-- Step 4 of the written proof: for large `D`, the main terms at the levels `N_f(D) - 1` and `N_f(D)`
enclose `D`, up to the errors. -/
theorem level_between (f : Family) (K : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ D : ℝ in atTop, ∃ N : ℕ,
    positivityLevel f D = (N : ℕ∞) ∧ K ≤ N ∧ 1 < N ∧ (∀ n, N ≤ n → IsPositiveIn f n D) ∧
    ¬ IsPositiveIn f (N - 1) D ∧
    D ≤ mainTerm (rate f) (Real.log N) + B / Real.log N ^ 2 ∧
    mainTerm (rate f) (Real.log (N - 1 : ℕ)) - B / Real.log (N - 1 : ℕ) ^ 2 ≤ D := by
  obtain ⟨B, hB⟩ := main_level f
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hB
  set n₁ := max n₀ (K + 1) with hn₁
  obtain ⟨d₁, -, h31, -, hd₁, -⟩ := hn₀ n₁ (le_max_left _ _)
  refine ⟨|B|, abs_nonneg B, ?_⟩
  filter_upwards [eventually_ge_atTop d₁, eventually_gt_atTop 3] with D h1 h3
  obtain ⟨M, hM⟩ := eventually_isPositiveIn f D h3
  obtain ⟨N, a1, a2, a3, a4⟩ := positivityLevel_exists f D hM
  have hN : n₁ < N := by
    by_contra hc
    exact ((hd₁ D h3).1 (a3 n₁ (not_lt.1 hc))).not_ge h1
  have hn01 : n₀ ≤ n₁ := le_max_left _ _
  have hK1 : K + 1 ≤ n₁ := le_max_right _ _
  have hbd : ∀ (a b c L : ℝ), |a - b| ≤ c / L ^ 2 → a ≤ b + |c| / L ^ 2 ∧ b - |c| / L ^ 2 ≤ a := by
    intro a b c L h
    have : c / L ^ 2 ≤ |c| / L ^ 2 := div_le_div_of_nonneg_right (le_abs_self c) (sq_nonneg L)
    have := abs_le.1 h
    constructor <;> linarith
  refine ⟨N, a1, by omega, by omega, a3, a4 (by omega), ?_, ?_⟩
  · obtain ⟨d, -, -, -, h4, -, -, -, h5⟩ := hn₀ N (by omega)
    exact ((h4 D h3).1 (a3 N le_rfl)).le.trans (hbd _ _ _ _ h5).1
  · obtain ⟨d, -, -, -, h4, -, -, -, h5⟩ := hn₀ (N - 1) (by omega)
    have h6 : d ≤ D := not_lt.1 fun h => a4 (by omega) ((h4 D h3).2 h)
    exact (hbd _ _ _ _ h5).2.trans h6

/-- The number `log N_f(D)`. -/
def logLevel (f : Family) (D : ℝ) : ℝ := Real.log ((positivityLevel f D).toNat : ℝ)

theorem tendsto_logLevel (f : Family) : Tendsto (logLevel f) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  obtain ⟨K, hK⟩ := eventually_atTop.1 (tendsto_log_nat.eventually_ge_atTop a)
  obtain ⟨B, -, h⟩ := level_between f K
  filter_upwards [h] with D hD
  obtain ⟨N, h1, h2, -⟩ := hD
  rw [logLevel, h1, ENat.toNat_natCast]
  exact hK N h2

/-- The displayed relation between `D` and `log N_f(D)` in Step 4 of the written proof. -/
theorem logLevel_relation (f : Family) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ D : ℝ in atTop,
    |D - mainTerm (rate f) (logLevel f D)| ≤ B / logLevel f D ^ 2 := by
  obtain ⟨B, hB0, h⟩ := level_between f 3
  set Z : ℝ := (riemannZeta 2).re + (riemannZeta 3).re with hZ
  have hk := rate_ge_one f
  -- constants: |Z| handles the unknown sign of the zeta values
  refine ⟨4 * B + 16 * rate f + 32 * |Z|, by positivity, ?_⟩
  filter_upwards [h, (tendsto_logLevel f).eventually_ge_atTop 4] with D hD h4
  obtain ⟨N, h1, h3, -, -, -, hu, hl⟩ := hD
  rw [logLevel, h1, ENat.toNat_natCast] at h4 ⊢
  set l := Real.log N with hl'
  set l' := Real.log (N - 1 : ℕ) with hl''
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast h3
  have hN1 : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hll : l' ≤ l := Real.log_le_log (by rw [hN1]; linarith) (by rw [hN1]; linarith)
  -- `log N - log (N - 1) ≤ 2 / N` and `N = exp l ≥ l ^ 2 / 2`
  have hNl : (N : ℝ) = Real.exp l := (Real.exp_log (by linarith)).symm
  have hexp : l ^ 2 / 2 ≤ N := by
    rw [hNl]
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ l by linarith)
    linarith
  have hdiff : l - l' ≤ 4 / l ^ 2 := by
    have h5 : l - l' ≤ 2 / N := by
      rw [hl', hl'', hN1, ← Real.log_div (by linarith) (by linarith)]
      refine (Real.log_le_sub_one_of_pos (by apply div_pos <;> linarith)).trans ?_
      rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    refine h5.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have hd1 : l - l' ≤ 1 := hdiff.trans (by rw [div_le_one (by positivity)]; nlinarith)
  have hl2 : l / 2 ≤ l' := by linarith
  have hl0 : 0 < l' := by linarith
  have hBB : B / l' ^ 2 ≤ 4 * B / l ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : l ^ 2 ≤ 4 * l' ^ 2 := by nlinarith
    nlinarith
  have hZZ : |2 * Z / l' - 2 * Z / l| ≤ 16 * |Z| / l ^ 2 := by
    have e : 2 * Z / l' - 2 * Z / l = 2 * Z * ((l - l') / (l' * l)) := by
      field_simp
    have h6 : 0 ≤ (l - l') / (l' * l) := div_nonneg (by linarith) (by positivity)
    have h7 : (l - l') / (l' * l) ≤ 2 / l ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hl0 (show 0 < l by linarith)]
    rw [e, abs_mul, abs_mul, abs_of_nonneg h6, abs_two]
    calc 2 * |Z| * ((l - l') / (l' * l)) ≤ 2 * |Z| * (2 / l ^ 2) := by gcongr
      _ ≤ 16 * |Z| / l ^ 2 := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
        linarith [abs_nonneg Z]
  have hsplit : (4 * B + 16 * rate f + 32 * |Z|) / l ^ 2 =
      4 * B / l ^ 2 + 4 * rate f * (4 / l ^ 2) + 2 * (16 * |Z| / l ^ 2) := by ring
  have hZ0 : 0 ≤ 16 * |Z| / l ^ 2 := by positivity
  have hB1 : 0 ≤ B / l ^ 2 := by positivity
  have hB2 : 4 * B / l ^ 2 = 4 * (B / l ^ 2) := by ring
  have hZa := abs_le.1 hZZ
  have hkd : 2 * rate f * (l - l') ≤ 4 * rate f * (4 / l ^ 2) := by
    have : 0 ≤ 4 / l ^ 2 := by positivity
    nlinarith
  have hk0 : 0 ≤ 4 * rate f * (4 / l ^ 2) := by positivity
  simp only [mainTerm, ← hZ] at hu hl ⊢
  rw [hsplit, abs_le]
  constructor <;> nlinarith

/-- Part (c), for each family `f` with `k = k(f)`: `N_f(D)` is finite for every real `D > 3`, and as
the real number `D` tends to infinity,
`log N_f(D) = (D - 2) / (2 k) - γ - 2 (ζ(2) + ζ(3)) / D + O(1 / D²)`. -/
theorem last_exceptional_level (f : Family) :
    (∀ D : ℝ, 3 < D → positivityLevel f D ≠ ⊤) ∧
    (fun D : ℝ => Real.log ((positivityLevel f D).toNat : ℝ) -
        ((D - 2) / (2 * rate f) - Real.eulerMascheroniConstant
          - 2 * ((riemannZeta 2).re + (riemannZeta 3).re) / D))
      =O[atTop] fun D : ℝ => 1 / D ^ 2 := by
  constructor
  · intro D hD
    obtain ⟨-, N, h, -⟩ := finitely_many_failures f D hD
    rw [h]; exact ENat.natCast_ne_top N
  obtain ⟨B, hB0, h⟩ := logLevel_relation f
  set Z : ℝ := (riemannZeta 2).re + (riemannZeta 3).re with hZ
  set g := Real.eulerMascheroniConstant with hg
  have hk := rate_ge_one f
  set k := rate f with hkdef
  clear_value Z k
  set E : ℝ := B + 2 * k * |g| + 2 + 2 * |Z| with hE
  have hE0 : 0 ≤ E := by positivity
  refine IsBigO.of_bound (B * (16 * k ^ 2) + |Z| * E * 8) ?_
  filter_upwards [h, (tendsto_logLevel f).eventually_ge_atTop (E + 1), eventually_gt_atTop 1]
    with D hD hl hD1
  change ‖logLevel f D - _‖ ≤ _
  set l := logLevel f D with hldef
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  -- a first, rough estimate
  have hrough : |D - 2 * k * l| ≤ E := by
    have e : D - 2 * k * l = (D - mainTerm k l) + 2 * k * g + 2 + 2 * Z / l := by
      simp only [mainTerm, ← hZ, ← hg]; ring
    rw [e]
    have h1 : B / l ^ 2 ≤ B := div_le_self hB0 (one_le_pow₀ hl1)
    have h2 : |2 * Z / l| ≤ 2 * |Z| := by
      rw [abs_div, abs_mul, abs_two, abs_of_pos hl0]
      exact div_le_self (by positivity) hl1
    have h3 : |2 * k * g| = 2 * k * |g| := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
    calc |D - mainTerm k l + 2 * k * g + 2 + 2 * Z / l|
        ≤ |D - mainTerm k l| + |2 * k * g| + |2| + |2 * Z / l| :=
          (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans
            (add_le_add_left (abs_add_le _ _) _)) _)
      _ ≤ E := by rw [h3, abs_two, hE]; linarith
  have hr := abs_le.1 hrough
  have hDl : D ≤ 4 * k * l := by nlinarith
  have hD0 : 0 < D := by linarith
  have hBl : B / l ^ 2 ≤ B * (16 * k ^ 2) / D ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : D ^ 2 ≤ (4 * k * l) ^ 2 := pow_le_pow_left₀ hD0.le hDl 2
    nlinarith
  have hinv : |Z / (k * l) - 2 * Z / D| ≤ |Z| * E * 4 / D ^ 2 := by
    have e : Z / (k * l) - 2 * Z / D = Z * ((D - 2 * k * l) / (k * l * D)) := by
      field_simp
    rw [e, abs_mul, abs_div, abs_of_pos (show 0 < k * l * D by positivity),
      show |Z| * E * 4 / D ^ 2 = |Z| * (E * 4 / D ^ 2) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg Z)
    refine (div_le_div_of_nonneg_right hrough (by positivity)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : D ^ 2 ≤ 4 * (k * l * D) := by nlinarith
    nlinarith
  have e : l - ((D - 2) / (2 * k) - g - 2 * Z / D) =
      -((D - mainTerm k l) / (2 * k)) - (Z / (k * l) - 2 * Z / D) := by
    simp only [mainTerm, ← hZ, ← hg]
    field_simp
    ring
  rw [e, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show 0 < 1 / D ^ 2 by positivity),
    mul_one_div, add_div]
  refine (abs_sub _ _).trans (add_le_add ?_ (hinv.trans ?_))
  · rw [abs_neg, abs_div, abs_of_pos (show 0 < 2 * k by linarith)]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans (hD.trans hBl)
  · gcongr
    linarith

theorem level_ratio (f : Family) : Tendsto (fun D : ℝ => ((positivityLevel f D).toNat : ℝ) /
    Real.exp ((D - 2) / (2 * rate f) - Real.eulerMascheroniConstant)) atTop (𝓝 1) := by
  have h1 := (last_exceptional_level f).2.trans_tendsto
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
  have h2 : Tendsto (fun D : ℝ => 2 * ((riemannZeta 2).re + (riemannZeta 3).re) / D)
    atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h3 := (Real.continuous_exp.tendsto _).comp (h1.sub h2)
  rw [sub_zero, Real.exp_zero] at h3
  refine h3.congr' ?_
  filter_upwards [(tendsto_logLevel f).eventually_gt_atTop 0] with D hD
  have h4 : 0 < ((positivityLevel f D).toNat : ℝ) := by
    rcases Nat.eq_zero_or_pos (positivityLevel f D).toNat with h | h
    · rw [logLevel, h] at hD; simp at hD
    · exact_mod_cast h
  simp only [Function.comp]
  rw [← Real.exp_log h4, ← Real.exp_sub, Real.log_exp]
  congr 1
  ring

/-- The consequences stated in part (c): as the real number `D` tends to infinity, the ratios of
`N_P(D)` to `e^(-1-γ) e^(D/2)`, and of `N_R(D)` and `N_S(D)` to `e^(-1/2-γ) e^(D/4)`, tend to 1. -/
theorem last_exceptional_level_equivalents :
    Tendsto (fun D : ℝ => ((positivityLevel .P D).toNat : ℝ) /
      (Real.exp (-1 - Real.eulerMascheroniConstant) * Real.exp (D / 2))) atTop (𝓝 1) ∧
    Tendsto (fun D : ℝ => ((positivityLevel .R D).toNat : ℝ) /
      (Real.exp (-1 / 2 - Real.eulerMascheroniConstant) * Real.exp (D / 4))) atTop (𝓝 1) ∧
    Tendsto (fun D : ℝ => ((positivityLevel .S D).toNat : ℝ) /
      (Real.exp (-1 / 2 - Real.eulerMascheroniConstant) * Real.exp (D / 4))) atTop (𝓝 1) := by
  refine ⟨(level_ratio .P).congr fun D => ?_, (level_ratio .R).congr fun D => ?_,
    (level_ratio .S).congr fun D => ?_⟩ <;>
  · rw [← Real.exp_add]
    congr 2
    simp only [rate]
    ring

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
  obtain ⟨B, -, hB⟩ := level_between .P 2
  have h2 : Tendsto (fun D : ℝ => (((positivityLevel .P D).toNat - 1 : ℕ) : ℝ) /
      Real.exp ((D - 2) / 2 - Real.eulerMascheroniConstant)) atTop (𝓝 1) := by
    have h1 := level_ratio .P
    simp only [rate, mul_one] at h1
    have h3 : Tendsto (fun D : ℝ => 1 / Real.exp ((D - 2) / 2 - Real.eulerMascheroniConstant))
        atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop (Real.tendsto_exp_atTop.comp ?_)
      refine tendsto_atTop_add_const_right _ _ (Tendsto.atTop_div_const two_pos ?_)
      exact tendsto_atTop_add_const_right _ _ tendsto_id
    have h4 := h1.sub h3
    rw [sub_zero] at h4
    refine h4.congr' ?_
    filter_upwards [hB] with D hD
    obtain ⟨N, a1, a2, -⟩ := hD
    rw [a1, ENat.toNat_natCast, Nat.cast_sub (by omega), Nat.cast_one, ← sub_div]
  refine ⟨?_, h2, ?_⟩
  · filter_upwards [hB, eventually_gt_atTop 3] with D hD h3
    obtain ⟨N, a1, a2, -, a3, a4, -⟩ := hD
    rw [a1, ENat.toNat_natCast]
    constructor
    · refine ⟨by omega, ?_⟩
      simp only [IsPositiveIn, not_forall, not_lt] at a4
      obtain ⟨J, hJ, hb⟩ := a4
      exact ⟨J, hJ, hb⟩
    · rintro n ⟨h1, J, hJ, hb⟩
      by_contra hc
      exact (a3 n (by omega) J hJ).not_ge hb
  · set g := Real.eulerMascheroniConstant with hg
    have hg1 : g < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
    refine ⟨(1 - g) / 4, by linarith, ?_⟩
    have h5 : Tendsto (fun D : ℝ => (1 - g) / 4 * D) atTop atTop :=
      tendsto_id.const_mul_atTop (by linarith)
    filter_upwards [h2.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
      h5.eventually_ge_atTop (2 + g)] with D h6 h7
    rw [lt_div_iff₀ (Real.exp_pos _)] at h6
    refine le_trans ?_ h6.le
    have h8 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (1 : ℝ)
      norm_num at this ⊢
      linarith
    calc Real.exp ((1 - g) / 4 * D) * Real.exp (g * (D - 2) / 2)
        ≤ Real.exp (-1) * Real.exp ((D - 2) / 2 - g) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have hg0 : 0 < g := by
            have := Real.one_half_lt_eulerMascheroniConstant
            linarith
          nlinarith
      _ ≤ _ := by gcongr

end SharpCriticalDimensionsStringResidues
