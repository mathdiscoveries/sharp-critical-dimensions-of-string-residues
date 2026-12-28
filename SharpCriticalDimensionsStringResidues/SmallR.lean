/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpCriticalDimensionsStringResidues.SmallRoutine

/-!
# The exact computation for `R_n`, `3 ≤ n ≤ 20`

Each theorem is one run of the test `smallCheck` in Lean's kernel, at the level in its name and with the
rational dimension in its statement as the upper end of the bracket.
-/

@[expose] public section

namespace SharpCriticalDimensionsStringResidues

theorem checkR3 : smallCheck .R 3 (13) = true := by decide +kernel

theorem checkR4 : smallCheck .R 4 (13) = true := by decide +kernel

theorem checkR5 : smallCheck .R 5 (13) = true := by decide +kernel

theorem checkR6 : smallCheck .R 6 (14) = true := by decide +kernel

theorem checkR7 : smallCheck .R 7 (15) = true := by decide +kernel

theorem checkR8 : smallCheck .R 8 (15) = true := by decide +kernel

theorem checkR9 : smallCheck .R 9 (15) = true := by decide +kernel

theorem checkR10 : smallCheck .R 10 (16) = true := by decide +kernel

theorem checkR11 : smallCheck .R 11 (16) = true := by decide +kernel

theorem checkR12 : smallCheck .R 12 (17) = true := by decide +kernel

theorem checkR13 : smallCheck .R 13 (17) = true := by decide +kernel

theorem checkR14 : smallCheck .R 14 (17) = true := by decide +kernel

theorem checkR15 : smallCheck .R 15 (17) = true := by decide +kernel

theorem checkR16 : smallCheck .R 16 (35/2) = true := by decide +kernel

theorem checkR17 : smallCheck .R 17 (35/2) = true := by decide +kernel

theorem checkR18 : smallCheck .R 18 (18) = true := by decide +kernel

theorem checkR19 : smallCheck .R 19 (18) = true := by decide +kernel

theorem checkR20 : smallCheck .R 20 (18) = true := by decide +kernel

end SharpCriticalDimensionsStringResidues
