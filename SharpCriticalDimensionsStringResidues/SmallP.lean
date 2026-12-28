/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.SmallRoutine

/-!
# The exact computation for `P_n`, `3 ≤ n ≤ 30`

Each theorem is one run of the test `smallCheck` in Lean's kernel, at the level in its name and with the
rational dimension in its statement as the upper end of the bracket.
-/

@[expose] public section

namespace SharpCriticalDimensionsStringResidues

theorem checkP3 : smallCheck .P 3 (11) = true := by decide +kernel

theorem checkP4 : smallCheck .P 4 (12) = true := by decide +kernel

theorem checkP5 : smallCheck .P 5 (11) = true := by decide +kernel

theorem checkP6 : smallCheck .P 6 (11) = true := by decide +kernel

theorem checkP7 : smallCheck .P 7 (11) = true := by decide +kernel

theorem checkP8 : smallCheck .P 8 (12) = true := by decide +kernel

theorem checkP9 : smallCheck .P 9 (11) = true := by decide +kernel

theorem checkP10 : smallCheck .P 10 (12) = true := by decide +kernel

theorem checkP11 : smallCheck .P 11 (11) = true := by decide +kernel

theorem checkP12 : smallCheck .P 12 (12) = true := by decide +kernel

theorem checkP13 : smallCheck .P 13 (23/2) = true := by decide +kernel

theorem checkP14 : smallCheck .P 14 (12) = true := by decide +kernel

theorem checkP15 : smallCheck .P 15 (23/2) = true := by decide +kernel

theorem checkP16 : smallCheck .P 16 (12) = true := by decide +kernel

theorem checkP17 : smallCheck .P 17 (23/2) = true := by decide +kernel

theorem checkP18 : smallCheck .P 18 (12) = true := by decide +kernel

theorem checkP19 : smallCheck .P 19 (47/4) = true := by decide +kernel

theorem checkP20 : smallCheck .P 20 (12) = true := by decide +kernel

theorem checkP21 : smallCheck .P 21 (12) = true := by decide +kernel

theorem checkP22 : smallCheck .P 22 (12) = true := by decide +kernel

theorem checkP23 : smallCheck .P 23 (12) = true := by decide +kernel

theorem checkP24 : smallCheck .P 24 (12) = true := by decide +kernel

theorem checkP25 : smallCheck .P 25 (12) = true := by decide +kernel

theorem checkP26 : smallCheck .P 26 (49/4) = true := by decide +kernel

theorem checkP27 : smallCheck .P 27 (49/4) = true := by decide +kernel

theorem checkP28 : smallCheck .P 28 (49/4) = true := by decide +kernel

theorem checkP29 : smallCheck .P 29 (49/4) = true := by decide +kernel

theorem checkP30 : smallCheck .P 30 (25/2) = true := by decide +kernel

end SharpCriticalDimensionsStringResidues
