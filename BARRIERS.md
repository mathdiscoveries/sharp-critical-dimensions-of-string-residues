# Formalization status (`SharpCriticalDimensionsStringResidues`)

**All 14 compared theorems are proved. No theorem assumes an external result.**

The library uses no `sorry`, no `native_decide`, and only the axioms `propext`, `Classical.choice` and `Quot.sound`. The placeholders in `Challenge.lean` are intentional.

| # | Compared theorem | Status | Module |
|---|---|---|---|
| 1 | `gegenbauer_generating_function` | proved | `GeneratingFunction` |
| 2 | `gegenbauer_expansion` | proved | `Expansion` |
| 3 | `residue_polynomials` | proved | `Residues` |
| 4 | `lowest_allowed_index` | proved | `Residues` |
| 5 | `lowest_spin_fails_first` | proved | `Consequences` |
| 6 | `lowest_spin_decides` | proved | `Consequences` |
| 7 | `critical_dimension_expansion` | proved | `Consequences` |
| 8 | `critical_dimension_leading_terms` | proved | `Consequences` |
| 9 | `last_exceptional_level` | proved | `Consequences` |
| 10 | `last_exceptional_level_equivalents` | proved | `Consequences` |
| 11 | `finitely_many_failures` | proved | `Consequences` |
| 12 | `superstring_last_level` | proved | `Consequences` |
| 13 | `small_levels` | proved | `SmallLevels` |
| 14 | `critical_dimension_three` | proved | `LevelThree` |

## Earlier results and scope

These works explain the questions and the choice of polynomials. None is an external premise of the compared theorems.

- Arkani-Hamed, Eberhardt, Huang and Mizera ([arXiv:2201.11575](https://arxiv.org/abs/2201.11575), §4.3.1) give an expansion for the ordered open superstring at fixed spin and dimension. They expect only finitely many exceptional levels and suggest a scale of exp(γ(D−2)/2) without a rigorous bound. They also obtain the known obstruction D ≤ 10 at level three. The scalar coefficient of P₃ vanishes at D = 10. D. Valentino ([Zenodo](https://doi.org/10.5281/zenodo.24980705)) treats this threshold in Lean for integer D ≥ 4.
- Mansfield ([arXiv:2502.20372](https://arxiv.org/abs/2502.20372)) proves nonnegativity of the superstring coefficients at every level for 3 < D ≤ 10 and asks in §4 for a rigorous form of low-spin control. Bo Wang ([arXiv:2403.00906](https://arxiv.org/abs/2403.00906), §4.1.2) checks spin zero along trajectories. Palacios Vilela ([Zenodo](https://doi.org/10.5281/zenodo.25459527), Lemma 3.1) gives central-difference inequalities implying strict positivity of the allowed coefficients of P_n at D = 10 for n ≥ 256.
- Gross, Harvey, Martinec and Rohm ([1986](https://doi.org/10.1016/0550-3213(86)90146-X)) give the heterotic background. Boisvert, Knop and Rastelli ([arXiv:2606.09980](https://arxiv.org/abs/2606.09980), (2.18)) give the reduced amplitude. Huang, Wan, Wang and Zhou ([arXiv:2612.39162](https://arxiv.org/abs/2612.39162), (5.13)) give a singlet residue whose formula at N = 2 yields R_n/(n!)². This substitution does not extend their uniqueness result to the abelian group. The polarization factors in Arkani-Hamed et al. (2.3) give, up to positive multiples on the pole, 1 and x² + 3 for the two transverse choices, hence R_n and S_n.
- Haiyong Wang ([arXiv:1412.2525](https://arxiv.org/abs/1412.2525), Theorem 3.2) derives the Cantero–Iserles contour formula used in the written proof. The large-level result here controls all allowed spins as the dimension grows with log n. It identifies the first zero, the next correction to the critical dimension and the asymptotic location of the last exceptional level for the three families.

## Outside the compared theorems

- **The origin of the polynomials.** The theorems concern the polynomials `P_n`, `R_n` and `S_n` given by their formulas. That they are residues of superstring and heterotic tree amplitudes is background and is not stated in Lean.
- **Unitarity.** Unitarity requires nonnegative Gegenbauer coefficients at physical massive poles in diagonal elastic scalar channels. This applies to the two physical heterotic scalar choices. A single stripped cyclic ordering need not be a diagonal elastic amplitude. The theorems use the strict condition. Unitarity of the full string amplitudes is not a claim of this package.
- **Explicit thresholds.** The level from which the asymptotic theorems hold, and the constants in their error terms, exist but are not computed. This is so in the source statement too.
