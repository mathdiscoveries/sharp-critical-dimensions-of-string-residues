/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.SmallRoutine

/-!
# The exact computation for `P_n`, `31 ≤ n ≤ 40`

Each theorem is one run of the test `smallCheck` in Lean's kernel, at the level in its name and with the
rational dimension in its statement as the upper end of the bracket.
-/

@[expose] public section

namespace SharpCriticalDimensionsStringResidues

theorem checkP31 : smallCheck .P 31 (49/4) = true := by decide +kernel

theorem checkP32 : smallCheck .P 32 (25/2) = true := by decide +kernel

theorem checkP33 : smallCheck .P 33 (99/8) = true := by decide +kernel

theorem checkP34 : smallCheck .P 34 (25/2) = true := by decide +kernel

theorem checkP35 : smallCheck .P 35 (25/2) = true := by decide +kernel

theorem checkP36 : smallCheck .P 36 (25/2) = true := by decide +kernel

theorem checkP37 : smallCheck .P 37 (25/2) = true := by decide +kernel

theorem checkP38 : smallCheck .P 38 (51/4) = true := by decide +kernel

theorem checkP39 : smallCheck .P 39 (101/8) = true := by decide +kernel

theorem checkP40 : smallCheck .P 40 (51/4) = true := by decide +kernel

end SharpCriticalDimensionsStringResidues
