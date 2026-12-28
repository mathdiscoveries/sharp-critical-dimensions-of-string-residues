# Search log

> This package omits the external script described here.

Claim: The lowest spin fails first: sharp critical dimensions 2 log n and 4 log n for string residues
Written with the external script (the literature-search skill).

## Restatements

Common normalization: t = n(x-1)/2, u = -n(x+1)/2, P_n(x) = prod_{j=1}^{n-1}(t+j); R_n = -(tu/(n+1) + nu/(t+1) + nt/(u+1)) P_n^2; S_n = (x^2+3) R_n; lambda = (D-3)/2 > 0; quantifier: for all n >= n_0 (n_0 not computed), all real D > 3.

- **A. Harmonic analysis: positive definite functions on spheres (Schoenberg).** For integer d = D-1 >= 3, a polynomial f(x) = sum b_J C_J^((d-2)/2)(x) has all b_J >= 0 exactly when f(<x,y>) is a positive definite kernel on S^(d-1). For f = P, R, S and all sufficiently large n, the lowest allowed Schoenberg coefficient vanishes first at D_f(n) = 2k(log n + gamma) + 2 + 2(zeta(2)+zeta(3))/log n + O(1/log^2 n), with k = 1 for P and 2 for R, S. The other allowed coefficients are positive there. By (1.1) in the proof, if all coefficients were nonnegative at any larger D, they would also be nonnegative just above D_f(n), where the lowest coefficient is negative. Thus the largest integer D with all coefficients nonnegative is floor(D_f(n)). Strict positivity on all allowed indices requires D < D_f(n), so the largest such integer is ceil(D_f(n)) − 1. The sphere has dimension D − 2. Real D interpolates this by the Gegenbauer index. Objects: residue -> zonal kernel; spin J -> degree of the spherical harmonic; critical dimension -> largest sphere dimension floor(D_f(n)) − 2 for positive definiteness. A broader theorem would be a Schoenberg-coefficient criterion for polynomials with equally spaced zeros in [-1,1]. Status: exact translation for integer D; a search lead for real D.
- **B. Classical analysis and probability: moments of rising factorials under a beta law (Norlund polynomials, Bernoulli numbers of the second kind, Gregory coefficients).** Let X have the symmetric beta density proportional to (1-x^2)^(lambda-1/2) on [-1,1]. The lowest coefficient of an even f is E f(X); of an odd f it is a positive multiple of E X f(X). The claim says that E P_n(X) (n odd), E X P_n(X) (n even), E R_n(X) and E S_n(X) vanish in 3 < D <= 2k log n + 6 only at D_f(n). Objects: residue -> product with equally spaced nodes; sign of the lowest partial wave -> sign of a quadrature-error type integral with a Jacobi weight. A broader theorem would be a uniform asymptotic expansion in 1/log n of such integrals. Status: exact for the lowest coefficient only; positivity of the other spins has no counterpart here, so this is a search lead.

Search outcomes for the restatements:

- A: searched with Google Scholar ("positive definite functions on spheres Schoenberg coefficients ..."), zbMATH ("Schoenberg positive definite functions spheres Gegenbauer coefficients"), OpenAlex ("Schoenberg coefficients positive definite sphere dimension asymptotic polynomial largest dimension") and arXiv (0 records). The hits are about general isotropic kernels and dimension walks. None gives a largest dimension for polynomials with equally spaced zeros.
- B: searched with CORE ("asymptotic expansion integral of rising factorial beta weight ..."), Google Scholar ("Bernoulli numbers of the second kind asymptotic expansion ...") and zbMATH. No hit gives an expansion that is uniform when the beta parameter grows like log n.

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-25T16:33:59Z | zbmath |  |  | Partial-wave unitarity and closed-string amplitudes |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-25T16:33:59Z | datacite |  |  | Arkani-Hamed AND (string OR unitarity) | 126 | 10 | records/20261225T163359Z-datacite-arkani-hamed-and-string-or-unitarity.json |
| 2026-12-25T16:34:54Z | hexagon |  |  | critical dimension of superstring residues Gegenbauer positivity |  | 0 | error: HTTP 429: <?xml version="1.0" encoding="utf-8"?> <feed xmlns="http://www.w3.org/2005/Atom"> <title>Hexagon API error</title> <id>https://hexagonmath.org/api/query#error</id> <updated>2026-12-25T16:34:54.6; hexagonmath.org stopped until 2026-12-25T16:35:54Z |
| 2026-12-25T16:34:54Z | oeis |  |  | Gregory coefficients | 10+ | 10 | records/20261225T163454Z-oeis-gregory-coefficients.json |
| 2026-12-25T16:34:55Z | hexagon |  |  | heterotic string residue Gegenbauer positivity |  | 0 | error: hexagonmath.org stopped until 2026-12-25T16:35:54Z: HTTP 429, Retry-After: 60; nothing sent |
| 2026-12-25T16:34:55Z | hexagon |  |  | Veneziano amplitude low spin asymptotics |  | 0 | error: hexagonmath.org stopped until 2026-12-25T16:35:54Z: HTTP 429, Retry-After: 60; nothing sent |
| 2026-12-25T16:34:54Z | openalex |  |  | Veneziano amplitude partial wave unitarity critical dimension | 505 | 15 | records/20261225T163454Z-openalex-veneziano-amplitude-partial-wave-unitari.json |
| 2026-12-25T16:34:55Z | openalex |  |  | heterotic string residue Gegenbauer positivity | 25 | 15 | records/20261225T163455Z-openalex-heterotic-string-residue-gegenbauer-posi.json |
| 2026-12-25T16:34:54Z | scholar |  | novelty | positive definite functions on spheres Schoenberg coefficients polynomial critical dimension asymptotic |  | 10 | records/20261225T163454Z-scholar-positive-definite-functions-on-spheres-s.json |
| 2026-12-25T16:34:56Z | openalex |  |  | Partial-wave unitarity and closed-string amplitudes | 3537 | 15 | records/20261225T163456Z-openalex-partial-wave-unitarity-and-closed-string.json |
| 2026-12-25T16:34:58Z | scholar |  | novelty | superstring amplitude residues Gegenbauer coefficients positive critical dimension log n low spin fails |  | 10 | records/20261225T163457Z-scholar-superstring-amplitude-residues-gegenbaue.json |
| 2026-12-25T16:34:54Z | core |  | novelty | asymptotic expansion integral of rising factorial beta weight Norlund polynomials Gregory coefficients inverse powers of log n | 216879386 | 10 | records/20261225T163454Z-core-asymptotic-expansion-integral-of-rising.json |
| 2026-12-25T16:34:55Z | oeis |  |  | Gegenbauer expansion Veneziano | 0 | 0 | records/20261225T163455Z-oeis-gegenbauer-expansion-veneziano.json |
| 2026-12-25T16:34:54Z | zbmath |  |  | Veneziano amplitude unitarity | 14 | 14 | records/20261225T163454Z-zbmath-veneziano-amplitude-unitarity.json |
| 2026-12-25T16:35:05Z | oeis |  |  | 1.5772156649 | 0 | 0 | records/20261225T163505Z-oeis-1-5772156649.json |
| 2026-12-25T16:34:54Z | arxiv |  |  | string amplitude unitarity critical dimension Gegenbauer residue | 1 | 1 | records/20261225T163454Z-arxiv-string-amplitude-unitarity-critical-dime.json |
| 2026-12-25T16:35:10Z | zbmath |  |  | Virasoro-Shapiro partial wave | 1 | 1 | records/20261225T163510Z-zbmath-virasoro-shapiro-partial-wave.json |
| 2026-12-25T16:34:54Z | datacite |  |  | Veneziano AND (positivity OR unitarity OR Gegenbauer) | 148 | 15 | records/20261225T163454Z-datacite-veneziano-and-positivity-or-unitarity-or.json |
| 2026-12-25T16:35:34Z | zbmath |  |  | Schoenberg positive definite functions spheres Gegenbauer coefficients | 5 | 5 | records/20261225T163534Z-zbmath-schoenberg-positive-definite-functions-s.json |
| 2026-12-25T16:35:24Z | arxiv |  |  | Veneziano amplitude positivity partial wave | 8 | 8 | records/20261225T163524Z-arxiv-veneziano-amplitude-positivity-partial-w.json |
| 2026-12-25T16:35:45Z | zbmath |  |  | Soldate closed-string amplitudes |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-25T16:35:49Z | arxiv |  |  | superstring residue critical dimension asymptotics large level | 1 | 1 | records/20261225T163549Z-arxiv-superstring-residue-critical-dimension-a.json |
| 2026-12-25T16:35:39Z | datacite |  |  | heterotic AND (Gegenbauer OR partial-wave) | 25 | 15 | records/20261225T163539Z-datacite-heterotic-and-gegenbauer-or-partial-wave.json |
| 2026-12-25T16:36:08Z | arxiv |  |  | heterotic string tree-level unitarity partial waves | 1 | 1 | records/20261225T163608Z-arxiv-heterotic-string-tree-level-unitarity-pa.json |
| 2026-12-25T16:36:29Z | hexagon |  |  | critical dimension of superstring residues Gegenbauer positivity | 0 | 0 | records/20261225T163629Z-hexagon-critical-dimension-of-superstring-residu.json |
| 2026-12-25T16:36:29Z | scholar |  | novelty | superstring residue critical dimension |  | 10 | records/20261225T163629Z-scholar-superstring-residue-critical-dimension.json |
| 2026-12-25T16:36:29Z | openalex |  |  | type I superstring residue Gegenbauer coefficients critical dimension | 51 | 15 | records/20261225T163629Z-openalex-type-i-superstring-residue-gegenbauer-co.json |
| 2026-12-25T16:36:31Z | openalex |  |  | heterotic string gluon amplitude partial wave coefficients positivity | 286 | 15 | records/20261225T163631Z-openalex-heterotic-string-gluon-amplitude-partial.json |
| 2026-12-25T16:36:30Z | scholar |  | novelty | heterotic string residue Gegenbauer critical dimension partial wave unitarity |  | 10 | records/20261225T163630Z-scholar-heterotic-string-residue-gegenbauer-crit.json |
| 2026-12-25T16:36:33Z | openalex |  |  | low spin partial wave coefficients asymptotics large level Euler constant logarithm | 1898 | 15 | records/20261225T163633Z-openalex-low-spin-partial-wave-coefficients-asymp.json |
| 2026-12-25T16:36:29Z | hexagon |  |  | heterotic string residue Gegenbauer positivity | 0 | 0 | records/20261225T163629Z-hexagon-heterotic-string-residue-gegenbauer-posi.json |
| 2026-12-25T16:36:37Z | openalex |  |  | Where is tree-level heterotic string theory? | 5920 | 15 | records/20261225T163637Z-openalex-where-is-tree-level-heterotic-string-the.json |
| 2026-12-25T16:36:40Z | openalex |  |  | The Veneziano Amplitude in any Dimension and a Virasoro-Shapiro Partial Amplitude | 191 | 15 | records/20261225T163640Z-openalex-the-veneziano-amplitude-in-any-dimension.json |
| 2026-12-25T16:36:43Z | openalex |  |  | A Dispersive Bootstrap for the Virasoro-Shapiro Amplitude | 111 | 15 | records/20261225T163643Z-openalex-a-dispersive-bootstrap-for-the-virasoro.json |
| 2026-12-25T16:36:27Z | arxiv |  |  | Partial-wave unitarity and closed-string amplitudes | 4 | 4 | records/20261225T163627Z-arxiv-partial-wave-unitarity-and-closed-string.json |
| 2026-12-25T16:36:46Z | openalex |  |  | Half-ladder partial waves for all n,d with applications to string theory | 2990 | 15 | records/20261225T163646Z-openalex-half-ladder-partial-waves-for-all-n-d-wi.json |
| 2026-12-25T16:36:39Z | hexagon |  |  | Veneziano amplitude low spin asymptotics | 0 | 0 | records/20261225T163639Z-hexagon-veneziano-amplitude-low-spin-asymptotics.json |
| 2026-12-25T16:36:20Z | datacite |  |  | Mizera AND (unitarity OR Veneziano) | 13 | 13 | records/20261225T163620Z-datacite-mizera-and-unitarity-or-veneziano.json |
| 2026-12-25T16:36:46Z | arxiv |  |  | positive definite functions on spheres Gegenbauer coefficients polynomial equally spaced zeros | 0 | 0 | records/20261225T163646Z-arxiv-positive-definite-functions-on-spheres-g.json |
| 2026-12-25T16:36:29Z | datacite |  |  | Backus AND (half-ladder OR partial) | 13 | 13 | records/20261225T163629Z-datacite-backus-and-half-ladder-or-partial.json |
| 2026-12-25T16:38:08Z | arxiv |  |  | heterotic string Cartan amplitude | 0 | 0 | records/20261225T163808Z-arxiv-heterotic-string-cartan-amplitude.json |
| 2026-12-25T16:38:08Z | openalex |  |  | superstring residue P_n Gegenbauer positivity ten dimensions | 1 | 1 | records/20261225T163808Z-openalex-superstring-residue-p-n-gegenbauer-posit.json |
| 2026-12-25T16:38:08Z | scholar |  | novelty | Bernoulli numbers of the second kind asymptotic expansion logarithm integral of falling factorial Jacobi weight |  | 10 | records/20261225T163808Z-scholar-bernoulli-numbers-of-the-second-kind-asy.json |
| 2026-12-25T16:38:09Z | openalex |  |  | heterotic string Cartan scalars amplitude residue unitarity | 88 | 15 | records/20261225T163809Z-openalex-heterotic-string-cartan-scalars-amplitud.json |
| 2026-12-25T16:38:08Z | core |  | novelty | positivity Veneziano amplitude Gegenbauer coefficients low spin asymptotics | 12754494 | 10 | records/20261225T163808Z-core-positivity-veneziano-amplitude-gegenbaue.json |
| 2026-12-25T16:38:08Z | zbmath |  |  | heterotic string amplitude unitarity | 13 | 13 | records/20261225T163808Z-zbmath-heterotic-string-amplitude-unitarity.json |
| 2026-12-25T16:38:09Z | arxiv |  |  | Veneziano low spin asymptotics logarithm | 0 | 0 | records/20261225T163809Z-arxiv-veneziano-low-spin-asymptotics-logarithm.json |
| 2026-12-25T16:38:12Z | zbmath |  |  | asymptotics Gregory coefficients Norlund logarithm |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-25T16:38:15Z | arxiv |  |  | superstring residue | 26 | 15 | records/20261225T163815Z-arxiv-superstring-residue.json |
| 2026-12-25T16:37:35Z | datacite |  |  | Boisvert AND heterotic |  | 0 | error: HTTP 500: {'status': 400, 'title': '[429] {"error":{"root_cause":[],"type":"search_phase_execution_exception","reason":"","phase":"fetch","grouped":true,"failed_shards":[],"caused_by":{"type":"rejected_executio |
| 2026-12-25T16:39:47Z | openalex |  |  | Non-analytic terms of string amplitudes from partial waves | 20755 | 3 | records/20261225T163947Z-openalex-non-analytic-terms-of-string-amplitudes.json |
| 2026-12-25T16:39:48Z | openalex |  |  | Open string amplitudes: singularities, asymptotics and new representations | 7611 | 3 | records/20261225T163948Z-openalex-open-string-amplitudes-singularities-asy.json |
| 2026-12-25T16:38:52Z | datacite |  |  | Dore AND (string OR gravity) | 37 | 15 | records/20261225T163852Z-datacite-dore-and-string-or-gravity.json |
| 2026-12-25T18:06:45Z | openalex |  |  | cites:W4214526127 | 72 | 72 | records/20261225T180645Z-openalex-cites-w4214526127.json |
| 2026-12-25T18:07:46Z | openalex |  |  | superstring residue partial waves spin zero coefficient large level logarithm critical dimension growth | 54 | 15 | records/20261225T180746Z-openalex-superstring-residue-partial-waves-spin-z.json |
| 2026-12-25T18:07:47Z | zbmath |  |  | Norlund polynomials asymptotic logarithm | 1 | 1 | records/20261225T180747Z-zbmath-norlund-polynomials-asymptotic-logarithm.json |
| 2026-12-25T18:10:09Z | openalex |  |  | Schoenberg coefficients positive definite sphere dimension asymptotic polynomial largest dimension | 171 | 10 | records/20261225T181009Z-openalex-schoenberg-coefficients-positive-definit.json |
| 2026-12-25T18:10:09Z | scholar |  | novelty | On Unitarity of Tree-Level String Amplitudes fixed spin asymptotics finitely many negative coefficients rigorous bound all dimensions |  | 1 | records/20261225T181009Z-scholar-on-unitarity-of-tree-level-string-amplit.json |
| 2026-12-25T18:10:09Z | zbmath |  |  | critical dimension string amplitude residues Gegenbauer |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |
| 2026-12-25T18:10:26Z | zbmath |  |  | string amplitude Gegenbauer | 1 | 1 | records/20261225T181026Z-zbmath-string-amplitude-gegenbauer.json |
| 2026-12-25T18:10:43Z | hexagon |  |  | partial wave unitarity string amplitude | 0 | 0 | records/20261225T181043Z-hexagon-partial-wave-unitarity-string-amplitude.json |

## Candidates

No saved arXiv search response contains C5 or C7. The source column gives the arXiv editions read for these two papers.

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | scholar | arXiv:2608.25183 | Qi Chen and Yuan Yin, Exact All-Level Positivity of the Bosonic Veneziano Amplitude, 2026, arXiv:2608.25183 | relative | This coefficient vanishes at D = 26 and is negative for |
| C2 | scholar | arXiv:2201.11575 | Nima Arkani-Hamed, Lorenz Eberhardt, Yu-tin Huang and Sebastian Mizera, On Unitarity of Tree-Level String Amplitudes, 2022, arXiv:2201.11575 | relative | This only leads finitely many coefficients that can potentially be negative and can be checked by hand. However, we were unable to turn this |
| C3 | arxiv | arXiv:2502.20372 | Gareth Mansfield, Positivity of the Veneziano Amplitude in Ten Dimensions, 2025, arXiv:2502.20372 | relative | states that the positivity condition is controlled exclusively by the |
| C4 | arxiv | arXiv:2609.28617 | Jeffrey V. Backus, Half-ladder partial waves for all n,d with applications to string theory, 2026, arXiv:2609.28617 | relative | By constructing multi-particle positivity tests for the half-ladder and |
| C5 | OpenAlex, zbMATH, Google Scholar and CORE | arXiv:2110.01578 | Pronobesh Maity, Positivity of the Veneziano Amplitude in D=4, 2021, arXiv:2110.01578 | relative | We use this to read off an exact form of this coefficient on the leading Regge trajectory |
| C6 | scholar | arXiv:2212.03871 | Brad Bachu and Aaron Hillman, Stringy Completions of the Standard Model from the Bottom Up, 2022, arXiv:2212.03871 | relative | The bounding curve always corresponds to a spin-0 singlet of the |
| C7 | Original lead unrecorded. The later paper search returned OpenAlex W4405626148. | arXiv:2412.13368 | Justin Berman, Henriette Elvang, Nicholas Geiser and Loki L. Lin, Bootstrapping Extremal Scalar Amplitudes With and Without Supersymmetry, 2024, arXiv:2412.13368 | relative | stripped DBI amplitude has critical dimension exactly equal to 10 |
| C8 | openalex | arXiv:2408.03362 | Clifford Cheung, Aaron Hillman and Grant N. Remmen, Uniqueness Criteria for the Virasoro-Shapiro Amplitude, 2024, arXiv:2408.03362 | relative | we find positivity for all λ ≥ 0 |
| C9 | openalex | arXiv:2506.05253 | The Veneziano Amplitude in any Dimension and a Virasoro-Shapiro Partial Amplitude, arXiv:2506.05253 | relative | Explicitly checking the first many of these poles, |
| C10 | scholar | arXiv:2606.09980 | M. Boisvert, W. Knop and L. Rastelli, Where is tree-level heterotic string theory?, 2026, arXiv:2606.09980 | relative | of unitarity in terms of positivity of residues is not available, it follows from the worldsheet |
| C11 | arxiv | arXiv:2606.19283 | Yongjun Xu, A Dispersive Bootstrap for the Virasoro-Shapiro Amplitude, 2026, arXiv:2606.19283 | relative | used in the numerics, we show analytically that positivity selects the Virasoro-Shapiro spectrum. |
| C12 | web | doi:10.5281/zenodo.24980705 | The Quantum Gravity Frontier in Lean 4, 2026, doi:10.5281/zenodo.24980705 | relative | an analytic hemisphere estimate proves positivity for all low spins J(J + 7) ≤ 2n/3 at every n ≥ 80 |
| C13 | openalex | doi:10.1016/0370-2693(87)90302-9 | M. Soldate, Partial-wave unitarity and closed-string amplitudes, 1987, doi:10.1016/0370-2693(87)90302-9 | relative | The claim is checked explicitly on the four-dilaton tree amplitude of the superstring SST II in ten dimensions. The troublesome domain of interactions is the Regge region, effectively with one-graviton exchange in the t channel. [https://api.openaire.eu/search/publications?doi=10.1016%2F0370-2693%2887%2990302-9&format=json] |
| C14 | arxiv | arXiv:2409.09561 | On Unitarity of the Hypergeometric Amplitude (Mansfield and Spradlin) | relative | large-n asymptotics where j varies as some carefully-chosen function of n |
| C15 | openalex | arXiv:2212.00764 | On unitarity of the Coon amplitude (Bhardwaj, De, Spradlin and Volovich) | relative | We note that (4.24) is consistent with the formula (4.17) derived in [25]. |
| C16 | datacite | arXiv:2612.21148 | Regge residues and a limit curve of zeros in meromorphic scattering amplitudes (Guilleminot and Tourkine) | relative | estimate at fixed x gives no uniform control as J/n → 0. |
| C17 | openalex | doi:10.5281/zenodo.24812179 | Gaussian Moment Matching and the Largest Admissible Dimension | irrelevant | the largest Euclidean dimension in which a radial characteristic function remains positive definite |
| C18 | datacite | arXiv:2610.12318 | Cornering the Heterotic String (Chiang, Huang and Weng) | relative | yields a narrow numerical band closely bounded by the heterotic and simplest |
| C19 | scholar | https://www.researchgate.net/profile/M-Putinar/publication/275669979_Schoenberg's_positivity_theorem_in_fixed_dimension | Schoenberg's positivity theorem in fixed dimension | irrelevant | Search snippet only: "to positive semidefinite matrices of arbitrary size. Characterizing". Restatement A hit about matrices of fixed size, not a dimension threshold for zonal polynomials. |

## Unavailable

## Not searched

- Print monographs and theses on dual models from the 1970s, and unindexed seminar notes, were not searched.
- MathSciNet was not searched (subscription only).
- Soldate 1987: only the original abstract (OpenAIRE record) was read; the publisher's full text was not opened.
- F. Figueroa's thesis on dual models was seen only as an OpenAlex abstract; arXiv:2201.12331, 1908.08426 and 2208.02735 only as abstracts or search records; arXiv:2310.12207 only by a keyword search of its text. They treat deformed or fixed-dimension cases.
- Full texts were searched by keyword and read at the passages, not line by line.
- Hexagon was in a short cooldown at first; the same queries were repeated later and returned 0 records. Some zbMATH queries returned no entry or a server error.
