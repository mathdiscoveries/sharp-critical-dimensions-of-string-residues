/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.SmallRoutine

/-!
# The exact computation for `S_n`, `3 ≤ n ≤ 20`

Each theorem is one run of the test `smallCheck` in Lean's kernel, at the level in its name and with the
rational dimension in its statement as the upper end of the bracket.
-/

@[expose] public section

namespace SharpCriticalDimensionsStringResidues

theorem checkS3 : smallCheck .S 3 (14) = true := by decide +kernel

theorem checkS4 : smallCheck .S 4 (13) = true := by decide +kernel

theorem checkS5 : smallCheck .S 5 (14) = true := by decide +kernel

theorem checkS6 : smallCheck .S 6 (14) = true := by decide +kernel

theorem checkS7 : smallCheck .S 7 (15) = true := by decide +kernel

theorem checkS8 : smallCheck .S 8 (15) = true := by decide +kernel

theorem checkS9 : smallCheck .S 9 (16) = true := by decide +kernel

theorem checkS10 : smallCheck .S 10 (16) = true := by decide +kernel

theorem checkS11 : smallCheck .S 11 (16) = true := by decide +kernel

theorem checkS12 : smallCheck .S 12 (17) = true := by decide +kernel

theorem checkS13 : smallCheck .S 13 (17) = true := by decide +kernel

theorem checkS14 : smallCheck .S 14 (17) = true := by decide +kernel

theorem checkS15 : smallCheck .S 15 (17) = true := by decide +kernel

theorem checkS16 : smallCheck .S 16 (35/2) = true := by decide +kernel

theorem checkS17 : smallCheck .S 17 (18) = true := by decide +kernel

theorem checkS18 : smallCheck .S 18 (18) = true := by decide +kernel

theorem checkS19 : smallCheck .S 19 (18) = true := by decide +kernel

theorem checkS20 : smallCheck .S 20 (18) = true := by decide +kernel

end SharpCriticalDimensionsStringResidues
