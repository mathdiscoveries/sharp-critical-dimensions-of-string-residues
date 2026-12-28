/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.SmallP
public import SharpCriticalDimensionsStringResidues.SmallPHigh
public import SharpCriticalDimensionsStringResidues.SmallR
public import SharpCriticalDimensionsStringResidues.SmallS

/-!
# Small levels

For `P_n` with `3 ≤ n ≤ 40`, and for `R_n` and `S_n` with `3 ≤ n ≤ 20`, the critical dimension is the
first zero of the lowest allowed coefficient, and every other allowed coefficient is positive there.
The runs of the exact test are in the four imported modules.
-/

@[expose] public section

namespace SharpCriticalDimensionsStringResidues

/-- Small levels, by an exact computation: `P_n` for `3 ≤ n ≤ 40`, and `R_n` and `S_n` for
`3 ≤ n ≤ 20`. The critical dimension `d` is a real number greater than 3. It is the first zero of the
lowest allowed coefficient, which is strictly positive for `3 < D < d`. At `D = d` every other allowed
coefficient is strictly positive. -/
theorem small_levels (f : Family) (n : ℕ) (h3 : 3 ≤ n) (hn : n ≤ 20 ∨ (f = .P ∧ n ≤ 40)) :
    ∃ d : ℝ, criticalDimension f n = (d : EReal) ∧ 3 < d ∧
      spinCoeff d (residuePoly f n) (lowestIndex f n) = 0 ∧
      (∀ D : ℝ, 3 < D → D < d → 0 < spinCoeff D (residuePoly f n) (lowestIndex f n)) ∧
      (∀ J : ℕ, IsAllowed f n J → J ≠ lowestIndex f n → 0 < spinCoeff d (residuePoly f n) J) := by
  cases f
  · have h40 : n ≤ 40 := by omega
    interval_cases n
    · exact small_level_of_check h3 _ checkP3
    · exact small_level_of_check h3 _ checkP4
    · exact small_level_of_check h3 _ checkP5
    · exact small_level_of_check h3 _ checkP6
    · exact small_level_of_check h3 _ checkP7
    · exact small_level_of_check h3 _ checkP8
    · exact small_level_of_check h3 _ checkP9
    · exact small_level_of_check h3 _ checkP10
    · exact small_level_of_check h3 _ checkP11
    · exact small_level_of_check h3 _ checkP12
    · exact small_level_of_check h3 _ checkP13
    · exact small_level_of_check h3 _ checkP14
    · exact small_level_of_check h3 _ checkP15
    · exact small_level_of_check h3 _ checkP16
    · exact small_level_of_check h3 _ checkP17
    · exact small_level_of_check h3 _ checkP18
    · exact small_level_of_check h3 _ checkP19
    · exact small_level_of_check h3 _ checkP20
    · exact small_level_of_check h3 _ checkP21
    · exact small_level_of_check h3 _ checkP22
    · exact small_level_of_check h3 _ checkP23
    · exact small_level_of_check h3 _ checkP24
    · exact small_level_of_check h3 _ checkP25
    · exact small_level_of_check h3 _ checkP26
    · exact small_level_of_check h3 _ checkP27
    · exact small_level_of_check h3 _ checkP28
    · exact small_level_of_check h3 _ checkP29
    · exact small_level_of_check h3 _ checkP30
    · exact small_level_of_check h3 _ checkP31
    · exact small_level_of_check h3 _ checkP32
    · exact small_level_of_check h3 _ checkP33
    · exact small_level_of_check h3 _ checkP34
    · exact small_level_of_check h3 _ checkP35
    · exact small_level_of_check h3 _ checkP36
    · exact small_level_of_check h3 _ checkP37
    · exact small_level_of_check h3 _ checkP38
    · exact small_level_of_check h3 _ checkP39
    · exact small_level_of_check h3 _ checkP40
  · have h20 : n ≤ 20 := by simpa using hn
    interval_cases n
    · exact small_level_of_check h3 _ checkR3
    · exact small_level_of_check h3 _ checkR4
    · exact small_level_of_check h3 _ checkR5
    · exact small_level_of_check h3 _ checkR6
    · exact small_level_of_check h3 _ checkR7
    · exact small_level_of_check h3 _ checkR8
    · exact small_level_of_check h3 _ checkR9
    · exact small_level_of_check h3 _ checkR10
    · exact small_level_of_check h3 _ checkR11
    · exact small_level_of_check h3 _ checkR12
    · exact small_level_of_check h3 _ checkR13
    · exact small_level_of_check h3 _ checkR14
    · exact small_level_of_check h3 _ checkR15
    · exact small_level_of_check h3 _ checkR16
    · exact small_level_of_check h3 _ checkR17
    · exact small_level_of_check h3 _ checkR18
    · exact small_level_of_check h3 _ checkR19
    · exact small_level_of_check h3 _ checkR20
  · have h20 : n ≤ 20 := by simpa using hn
    interval_cases n
    · exact small_level_of_check h3 _ checkS3
    · exact small_level_of_check h3 _ checkS4
    · exact small_level_of_check h3 _ checkS5
    · exact small_level_of_check h3 _ checkS6
    · exact small_level_of_check h3 _ checkS7
    · exact small_level_of_check h3 _ checkS8
    · exact small_level_of_check h3 _ checkS9
    · exact small_level_of_check h3 _ checkS10
    · exact small_level_of_check h3 _ checkS11
    · exact small_level_of_check h3 _ checkS12
    · exact small_level_of_check h3 _ checkS13
    · exact small_level_of_check h3 _ checkS14
    · exact small_level_of_check h3 _ checkS15
    · exact small_level_of_check h3 _ checkS16
    · exact small_level_of_check h3 _ checkS17
    · exact small_level_of_check h3 _ checkS18
    · exact small_level_of_check h3 _ checkS19
    · exact small_level_of_check h3 _ checkS20

end SharpCriticalDimensionsStringResidues
