# The Lean proof beside the written proof

The written proof is `proof.md`. The Lean proof has the same frame: descent in the dimension, a comparison of the low spins with the lowest one, an expansion of the lowest coefficient, positivity of all higher allowed spins, and the final assembly (Section 6 of `proof.md`). It takes another route in three places, which are explained first. The table then goes through `proof.md` from start to end.

All names are in the namespace `SharpCriticalDimensionsStringResidues`. A module `X` is the file `SharpCriticalDimensionsStringResidues/X.lean`. No theorem assumes a cited result.

## Notation

- $L=\log n$, $\gamma$ is Euler's constant, $\lambda=(D-3)/2$, and $k$ is `rate f`: 1 for $P$ and 2 for $R$ and $S$. As in `proof.md`, $e$ is the lowest allowed index, `lowestIndex f n`.
- $m_J$ is the *monic* Gegenbauer polynomial of dimension $D$, `monicHarmonic D J`. For $D>3$ the polynomial $C_J^{(\lambda)}$ is a positive multiple of it (`gegenbauer_eq_monic`, `waveScale_pos`). `monicCoeff D J p` is the coefficient of $m_J$ in $p$, and `monicResidue f n D J` is that coefficient for $p=f_n$. For $D>3$ it has the sign of `spinCoeff D p J` (`spinCoeff_pos_iff`, `spinCoeff_neg_iff`, `spinCoeff_eq_zero_iff`). The monic polynomials also make sense at $D=3$.
- $s=n(1-x)/2$, so $x=1-2s/n$. In this variable $P_n$ is a positive multiple of $p(s)=\prod_{j=1}^{n-1}(1-s/j)$, `prodP n s`, and $A_n$ of $q(s)=\prod_{j=2}^{n-2}(1-s/j)$, `prodQ n s`. The *shape* of $f_n$, `shape f n s`, is $p$ for $P$ and $pq$ for $R$ and $S$. The *slow factor*, `slowFactor f n x`, is $1$ for $P$, $q_n(x)/q_n(1)$ for $R$ with the quartic $q_n$ of (1.2), and $q_n(x)(x^2+3)/(4q_n(1))$ for $S$.
- $w(s)=s^{\lambda-1/2}(1-s/n)^{\lambda-1/2}$ is `weight lam n s`.
- $c_J=C_J^{(\lambda)}/C_J^{(\lambda)}(1)$ is `normGeg lam J`, and $K=2J(J+2\lambda)/(2\lambda+1)$ is `slopeK lam J`.
- `powerSum p m` is $\sum_{i=1}^m i^{-p}$. So `powerSum 1 m` is the harmonic number $H_m$.
- `gridProd n e` is $\prod_{j=1}^{n-1}(x-(1-2j/n))^{e_j}$, and `gridDeg n e` is its degree. The multiplicities satisfy `IsWeight n k e`: $k$ is 1 or 2, $1\le e_j\le k$ for $1\le j\le n-1$, $e_j=k$ for $2\le j\le n-2$, and $e_{n-j}=e_j$. For $n\ge3$, $P_n$, $P_n^2$ and $P_nA_n$ are positive multiples of such products (`polyP_grid`, `polyP_sq_grid`, `polyP_mul_polyA_grid`).

## Where the route differs

### 1. Finite products in place of Gamma functions (Sections 2 and 3)

`proof.md` writes $P_n$ and $A_n$ through $\Gamma(n-s)$ and $1/\Gamma(1-s)$. Lean keeps the finite products $p(s)$ and $q(s)$ and estimates them directly. For the lowest coefficient put $z=1-s$ with $|z|\le1$. Then (`shape_factor`, $n\ge4$) the shape is the positive number $1/((n-1)(n-2)^{k-1})$ times

$$z\,\Big(\prod_{i=1}^{n-2}(1+z/i)e^{-z/i}\Big)^k\,\ell(z)\,e^{kH_{n-2}z},$$

where $\ell=1$ for $P$ and $\ell(z)=(1+z/(n-2))^{-1}$ for $R$ and $S$. Let $Z_r=\sum_{i=1}^{n-2}i^{-r}$, a partial sum of $\zeta(r)$. For $\lvert z\rvert\le1$ the $k$-th power of the product is $1-\tfrac{k}{2}Z_2z^2+\tfrac{k}{3}Z_3z^3+qz^4$ up to an error of at most a constant times $\lvert z\rvert^5$, where $\lvert q\rvert$ and the constant are bounded uniformly in $n$ (`expProd_pow_expansion`). So the main parameter is $M=kH_{n-2}$ in place of $M=k(L+\gamma)$. The passage to $\gamma$, $\zeta(2)$ and $\zeta(3)$ comes at the end, in `lowest_sign`.

### 2. Middle spins: an ellipse and a saddle point, without Bessel functions (replaces Section 4)

Let $f$ be `gridProd n e`, let $m\ge2$ be an integer, $D=2m+3$ and $\nu=J+m$. For $m\ge1$ and every real $h$ the coefficient of $m_J$ in a real polynomial $f$ is a positive multiple of

$$I_h(f)=\int_{-\pi}^{\pi}\int_0^1 e^{-i\nu\theta}x^m(1-u)^{m-1}f(ux)\,du\,d\theta,\qquad x=\cosh(h+i\theta)$$

(`polar_polynomial`). It is proved for powers of $x$, from the binomial theorem and a Beta integral, and follows for polynomials by linearity. If $f(-x)=(-1)^Jf(x)$, the two halves of the ellipse contribute equally, and it is enough to treat $\lvert\theta\rvert\le\pi/2$ (`polar_eq_two_half`).

On this half $f$ is compared with an exponential function $g$ that has the same value and the same logarithmic derivative at a real point $s_0$, in the variable $s$. The double integral of an exponential function $e^{az}$ with $a>0$ is a series with nonnegative terms, and a partial sum of it gives a lower bound (`re_polar_exp_ge`). This takes the place of the Bessel asymptotics (F7). As a function of $z=ux$, $g$ is a positive constant times $e^{az}$, where $a>0$ depends on $s_0$. The number $s_0$ solves the equation in `exists_saddle`, and the proof of `grid_spins` takes the $h$ with $a\sinh h=\nu$. Put $w=a\cosh(h)(1-u)$. Then $s_0$ belongs to the point $\theta=0$, $w=m$. This is close to the peak of the integrand for $g$, which is at $\theta=0$, $w=m-1$. On a region around these points, `IsNear`, a second order estimate bounds the weighted difference $\cosh^m(h)(1-u)^{m-1}\lvert f-g\rvert$ by an explicit integrable function with a factor $n/(2a)$, which is of order $1/L$ (`MidData.near_pointwise`). On the rest of the range $\lvert\theta\rvert\le\pi/2$, $0\le u\le1$ the weighted functions $f$ and $g$ are bounded separately (`MidData.far_prod`, `MidData.far_exp`). The sum of all errors is less than the main term (`MidData.numbers`), so the coefficient is positive (`MidData.coeff_pos`).

For all large $n$ this covers the integers $2\le m\le kL+4$ and the spins $\sqrt n\,L/40\le J\le n^{15/16}$ with the parity of $\deg f$.

### 3. High spins: a recursion with positive mass, without a saddle point (replaces Section 5)

Let $J=\deg f-2K$. In the variable $\omega$ with $x=(\omega+1/\omega)/2$, the coefficient of $m_J$ in $f$, for $D=2m+3$ and $m\ge1$, is a positive multiple of an integral over $\beta\in[0,1]$, with a nonnegative weight, of the coefficient $d_K$ of $\omega^{2K}$ in

$$\omega^{\deg f}f\big((\omega+1/\omega)/2\big)\,(1-\omega^2)(1-\beta\omega^2)^{m-1},$$

divided by its value at $\omega=0$ (`monicCoeff_eq_integral`). The logarithmic derivative of this polynomial gives $l\,d_l=\sum_{i=1}^l e_i\,d_{l-i}$ with $d_0=1$. The numbers $e_i$ are explicit: if $r_j$ is the multiplicity of the zero $1-2j/n$ in $f$, then $e_i=-\sum_{j=1}^{n-1}r_jT_{2i}(1-2j/n)-1-(m-1)\beta^i$ with the Chebyshev polynomials $T_{2i}$ (`recWeight`). They differ from $kn/(4i^2-1)$ by at most $21i^2+m$ (`abs_recWeight_sub`, for $n\ge3$, $m\ge1$, $i\ge1$ and $0\le\beta\le1$). The number $kn/(4i^2-1)$ is $kn\,i$ times the coefficient of $\zeta^i$ in the function $\psi(\zeta)$ of (5.3).

The theorem `renewal_pos` gives $d_K>0$ under the following conditions on real numbers $R>0$, $\eta\ge0$, $A\ge0$ and $P_i\ge0$ and natural numbers $M$ and $C$: $e_iR^i\ge P_i-\eta$ for $1\le i\le K$, $\sum_{i=1}^MP_i\ge K$, $(1+j)\sum_{j<i\le M}P_i\le A$ for all $j\ge1$, and $A+(K+1)E\le C(P_1-E)$ with $E=K\eta(K+1)^C$. So the rescaled weights are, up to a small error, at least nonnegative numbers with total mass at least $K$ and tails of order $1/j$, and $P_1$ is not too small. The idea is a comparison of $d_K$ with an average of earlier values of the sequence. Here $R=1-n^{-1/8}$. Since $\sum_i 1/(4i^2-1)=1/2$, the mass is nearly $kn/2$, and it is at least $K$ if $J\ge n^{15/16}$ (`cutWeight_mass`, `high_spin_pos`).

This covers indices $J$ with the parity of $\deg f$ in the range $n^{15/16}\le J\le\deg f$ for all large $n$, uniformly for integers $1\le m\le100(1+L)$. Together, the last two parts give `grid_spins`.

## Table

*Proved* means that the named theorems prove the step. *Replaced* means that they prove what takes its place, which can be weaker than the written step. The remark then says what Lean proves.

### Section 1. Tools

| Step in `proof.md` | Status | Theorems | Module | Remark |
|---|---|---|---|---|
| (F1), multiplication by $x$ | proved, in the monic normalisation | `X_mul_monicHarmonic_zero`, `X_mul_monicHarmonic_succ`, `monicCoeff_X_mul_zero`, `monicCoeff_X_mul_succ`, `recCoeff_pos` | `Monic` | $x\,m_{j+1}=m_{j+2}+b\,m_j$ and $x\,m_0=m_1$. The coefficients $b$ are positive for $D\ge3$. |
| (F2), connection formula | proved, in the monic normalisation | `monicCoeff_monicHarmonic`, `connCoeff_nonneg`, `connCoeff_pos` | `Descent`, `Crossing` | For $3\le D'\le D$ the coefficient of $m_{J-2i}$ of dimension $D'$ in $m_J$ of dimension $D$ is the explicit number `connCoeff`; it is nonnegative, and positive if $D'<D$. The other coefficients are 0. |
| (F3), integral formula | proved for $D\ge4$ | `integral_eq_spinCoeff` | `Orthogonality` | The integral over $[-1,1]$ is a positive multiple of $b_J(f;D)$ for every real polynomial $f$. Only $D\ge4$ is used, because the window lies at large $D$. |
| (F3), Rodrigues form | replaced | `polar_polynomial`, `monicCoeff_linProd` | `ContourFormula`, `KernelFormula` | It serves only for (5.1). The two formulas on the left take its place, in dimensions $2m+3$ with an integer $m\ge1$. |
| (F4), derivative, differential equation, maximum at $x=1$ | proved | `derivative_gegenbauer`, `gegenbauer_ode`, `abs_gegenbauer_le` | `NearOne`, `GegenbauerODE` | The first two hold for all real $\lambda$. The bound by the value at 1 on $[-1,1]$ is for $\lambda>0$. |
| (F4), simple zeros | replaced | `normGeg_near_one` | `NearOne` | The zeros serve only for Lemma 2.2, which Lean proves without them. |
| (F5), (F6), (F7) | replaced | `polar_polynomial`, `re_polar_exp_ge`, `monicCoeff_linProd` | `ContourFormula`, `ExponentialSpin`, `KernelFormula` | No Bessel function and no hypergeometric function appears in Lean. See the second and third parts above. |
| (1.1) | proved | `monicResidue_descent` | `Crossing` | For $n\ge1$ and $3\le D'\le D$, for the coefficients in the monic basis. |
| (M1) | proved | `isPositiveIn_of_le` | `Crossing` | For $n\ge1$ and $3<D'\le D$. |
| (M2) | proved | `monicResidue_pos_of_le` | `Crossing` | For $n\ge1$ and $3\le D'\le D$, for the coefficients in the monic basis. |
| $P_n=(t+1)(t+n-1)A_n$, the quotients in $R_n$ | proved | `polyP_eq_polyA`, `quotT_eq`, `quotU_eq` | `Residues` | For $n\ge3$. |
| (1.2) | proved | `polyR_eval_eq`, `quartic_pos` | `Residues` | For $n\ge3$: $R_n=P_nA_nq_n$ at every real $x$, and $a,b,c_0>0$. |
| (1.3) | proved | `polyR_eq_sum` | `Residues` | For $n\ge3$. |
| $A_n(x)=P_{n-2}(nx/(n-2))$ | replaced | `polyP_mul_polyA_grid` | `LargeSpins` | For $n\ge3$, $P_nA_n$ is written as a multiple of a product over the zeros $1-2j/n$, with multiplicity 1 at $j=1$ and $j=n-1$ and 2 at the others. |

### Section 2. Low spins

| Step in `proof.md` | Status | Theorems | Module | Remark |
|---|---|---|---|---|
| Substitution $x=1-2s/n$ | proved, with products | `polyP_eval_profile`, `polyA_eval_profile` | `Profile` | For $n\ge1$, $P_n$ and $A_n$ are positive multiples of $p(s)$ and $q(s)$. |
| (2.2) | proved for $n\ge4$, $D\ge4$ | `monicResidue_eq_integral` | `SpinIntegral` | For an allowed $J$ the coefficient is a positive multiple of the integral over $[0,n/2]$ of shape, slow factor, $c_J$ and $w$. |
| (2.3), (2.4) | replaced | `prodP_ge`, `prodQ_ge`, `shape_factor`, `abs_slowTotal_sub` | `Profile`, `LowestIntegral` | For $n\ge3$ and $0\le s\le1$: $p(s)\ge(1-s)n^{-s}$ and $q(s)\ge n^{-s}$. For $n\ge4$ and $0\le s\le2$: the exact factorisation of the first part above. The slowly varying factors together differ from 1 by at most $6L/n$ on $[0,2]$, for $n\ge100$, $L\ge20$ and $3/2\le\lambda\le2L+3/2$. |
| (2.5) | replaced | `shape_ge`, `shape_nonpos` | `Tail` | For $n\ge3$ the shape is at least $(1-s)n^{-ks}$ on $[0,1]$, so it is positive for $s<1$, and it is at most 0 on $[1,2]$. The strict sign on $(1,2)$ is not needed. |
| (2.6) | replaced | `main_mass` | `Tail` | For large $n$ and $1/2\le\lambda\le kL+3/2$ the integral of $(1-s)$ times shape, slow factor and $w$ over $[0,1]$ is at least $n^{-k-1/20}$. |
| Lemma 2.1 | replaced | `prodP_tail_small`, `prodP_tail_large`, `abs_shape_le`, `tail_pointwise` | `Tail` | For large $n$, $1/2\le\lambda\le kL+3/2$ and $2\le s\le n/2$: $s$ times the modulus of the shape times $w(s)$ is at most $n^{-k-1/4}s^{-2}$. This is smaller than the bound in (2.6) by a power of $n$. |
| Lemma 2.2, bounds on $[1-4/n,1]$ | replaced | `normGeg_near_one` | `NearOne` | Let $\lambda\ge3/2$, $J\ge1$, $1/2\le x_0<1$ and $K(1-x^2)\le(2\lambda+1)(x-1/2)$ on $[x_0,1]$. Then $c_J(x)\ge e^{-K(1-x)}$ and $c_J'(x)\ge(K/2)c_J(x)$ on $[x_0,1]$. The upper bound $c_J'\le Kc_J$ is not part of the statement. The proof uses it for the first of the two bounds. The proof uses integrating factors in place of the Riccati equation. |
| Lemma 2.2, bound for the derivative on $[-1,1]$ | proved | `abs_normGeg_deriv_le` | `NearOne` | For $\lambda>0$, the modulus of $c_J'$ is at most $K/2$ on $[-1,1]$. |
| Proposition A, comparison with $c_e$ | replaced | `exists_compare`, `integral_compare_pos` | `LowSpins` | With $r=\rho(1)$, the function $c_J-rc_e$ has a lower bound on $[0,1]$, is at most 0 on $[1,2]$ and is at most $(2K/n)s$ in modulus on $[2,n/2]$. The first theorem needs $n\ge10^4$, $L\ge30$ and bounds for $K$ that `slope_size` proves for $1\le J\le\sqrt nL/20$ and $kL-3/2\le\lambda\le kL+3/2$. |
| Proposition A | proved | `low_spins` | `LowSpins` | For large $n$ and $2kL\le D\le2kL+6$: if the coefficient of spin $e$ is nonnegative, the coefficient of every allowed spin $J$ with $e<J\le\sqrt nL/20$ is positive. |

### Section 3. The lowest coefficient

| Step in `proof.md` | Status | Theorems | Module | Remark |
|---|---|---|---|---|
| Expansion of $h$ and $g$ | replaced | `expProd_pow_expansion` | `ProductExpansion` | The finite product to the power $k$, for $k=1,2$, is expanded to fourth order in $z$ for $\lvert z\rvert\le1$, with an error of fifth order that is uniform in the number of factors. |
| Moments of the Gamma distribution | proved in the form that is used | `integral_pow_gammaWeight`, `moment_expansion` | `Moments` | The combination of the first, third, fourth and fifth moments of $1-X$ is given with an error $O(M^{-3})$, and the sixth moment is $O(M^{-3})$. This is for $M\ge1$, bounded coefficients, bounded $c$ and $M+c>0$. |
| Proposition C, (3.1) | replaced | `lowest_expansion` | `LowestCoefficient` | Let $M=kH_{n-2}$ and $c=(D-2)/2-M$. For large $n$ and $2kL\le D\le2kL+6$ some positive multiple of the lowest coefficient differs from $-c/M+k(Z_2(1+3c/2)+Z_3)/M^2$ by at most a constant times $M^{-3}$, with $Z_2$, $Z_3$ the partial sums up to $n-2$ of $\zeta(2)$, $\zeta(3)$. |
| Partial sums and constants | proved | `abs_powerSum_one_sub`, `zeta_re_sub_powerSum` | `ZetaSums` | $H_{n-2}=L+\gamma+O(1/n)$ for $n\ge4$, and $0\le\zeta(p)-\sum_{i\le m}i^{-p}\le2/(m+1)$ for $p\ge2$. |
| Consequences, (3.2), (3.3) | proved | `lowest_sign` | `LowestSign` | Let $E(n)$ be the right side of (3.3) without its error term. For some constant $B$, large $n$ and $2kL\le D\le2kL+6$ the lowest coefficient is negative if $D\ge E(n)+B/L^2$ and positive if $D\le E(n)-B/L^2$. This also gives the signs at the two ends of the window. |

### Section 4. Middle spins

| Step in `proof.md` | Status | Theorems | Module | Remark |
|---|---|---|---|---|
| Proposition B1 | replaced | `grid_spins` | `GridSpins` | For all large $n$, all `IsWeight n k e`, all integers $2\le m\le kL+4$ and all $J$ with $\sqrt nL/40\le J\le\deg$ and the parity of the degree, the coefficient of spin $J$ of `gridProd n e` in dimension $2m+3$ is positive. This contains the statements of B1 and of B2 for the dimension used there. |
| 4.1, contour representation and choice of $r$ | replaced | `polar_polynomial`, `exists_saddle` | `ContourFormula`, `SaddlePoint` | The double integral over an ellipse, and the point $s_0$ with the parameter $h$. |
| 4.2, reduction to the right half | replaced | `polar_eq_two_half`, `norm_polar_sub_half_le`, `MidData.norm_exp_rest_le` | `HalfPolar`, `MiddleSpins` | For the product the two halves are equal. For the exponential the left half is bounded. |
| 4.3, integrand, truncation, majorant, two types | replaced | `MidData.near_pointwise`, `MidData.far_exp`, `MidData.far_prod`, `MidData.norm_half_sub_le`, `MidData.main_ge`, `MidData.numbers`, `MidData.coeff_pos` | `NearPointwise`, `FarPointwise`, `MiddleSpins` | Explicit bounds under the conditions of `MidData`, which can be met for large $n$, integers $2\le m\le kL+4$ and $\sqrt nL/40\le J\le n^{15/16}$. For the sign of the coefficient $J$ must also have the parity of the degree. No sequences and no dominated convergence. |

### Section 5. High spins

| Step in `proof.md` | Status | Theorems | Module | Remark |
|---|---|---|---|---|
| Proposition B2 | replaced | `high_spin_pos`, `eventually_highScale`, `grid_spins` | `HighSpins`, `GridSpins` | For large $n$, integers $1\le m\le100(1+L)$ and $n^{15/16}\le J\le\deg$ with the parity of the degree. The rest of the range of B2 is in the range of the middle spins. |
| 5.1 (i), kernel | replaced | `monicCoeff_linProd`, `monicCoeff_eq_integral` | `KernelFormula`, `WeightedProduct` | For every integer $m\ge1$ and every product of linear factors with real zeros. The kernel is a polynomial, found from its recurrence. |
| 5.1 (ii), (iii), $P_n$ and $A_n$ on the circle | replaced | `abs_grid_sum_sub`, `abs_recWeight_sub`, `genPoly_logDer`, `IsLogDer.even_rec` | `ChebyshevSums`, `WeightedProduct`, `LogDerivative` | The sums of $T_{2i}$ over the zeros are compared with an integral, as in the trapezoidal rule. They enter through a logarithmic derivative of power series. |
| 5.1 (iv), 5.2, 5.3, constant $K$, saddle and majorant | replaced | `monicCoeff_gridProd_pos`, `cutWeight_mass`, `cutWeight_tail`, `renewal_pos` | `WeightedProduct`, `HighSpins`, `Renewal` | All $K$ are treated together. |

### Section 6. The theorem

| Step in `proof.md` | Status | Theorems | Module | Remark |
|---|---|---|---|---|
| Step 1, (6.1) | replaced | `monicCoeff_X_sq`, `polyR_spins`, `polyS_spins`, `large_spins` | `LargeSpins` | For large $n$, $3\le D\le2kL+6$ and every allowed $J>\sqrt nL/20$ the coefficient in the monic basis is positive. The written (6.1) reaches $D=2\lceil kL+3/2\rceil+3$, which can be larger than $2kL+6$. Step 2 needs only the window and the dimensions below it. |
| Step 2, part (a) | proved | `crossing`, `main_level`, `lowest_spin_decides` | `Crossing`, `MainLevel`, `Consequences` | `crossing` is the argument at one level $n\ge1$ with $\deg f_n\ge2$ on an interval $[a,b]$ with $a>3$. |
| Step 3, part (b) | proved | `critical_dimension_expansion`, `critical_dimension_leading_terms` | `Consequences` | |
| Step 4, part (c) | proved | `eventually_isPositiveIn`, `level_between`, `logLevel_relation`, `last_exceptional_level`, `level_ratio`, `last_exceptional_level_equivalents` | `Consequences` | |
| Step 5, part (d) | proved | `finitely_many_failures` | `Consequences` | |

### Remarks at the end of `proof.md`

They are not used in the proof.

| Remark | Status | Theorems | Module | Remark on Lean |
|---|---|---|---|---|
| Why the factor 2 | explanation, no separate statement | `shape_factor` | `LowestIntegral` | The factor 2 enters through the exponent $kH_{n-2}z$ with $k=2$. The limits $D_R(n)/D_P(n)\to2$ and $D_R(n)-2D_P(n)\to-2$ follow from `critical_dimension_leading_terms`, but no theorem states them. |
| Harmonic numbers | proved | `critical_dimension_harmonic` | `HarmonicForm` | Part (b) with $H_n$ in place of $\log n+\gamma$ and of $\log n$ in the denominator. |
| Published expectation | proved, the comparison of the two scales | `superstring_last_level` | `Consequences` | The derivation in the cited paper is not formalized. |
| Numbers | not part of the proof | | | Results of a program, exact for small $n$ and in floating-point arithmetic for larger $n$. The exact finite check of `target.md` is `small_levels`. It does not contain the bracket for $P_n$ at $n=100$, which is not formalized. |
| A zero at level $n$ does not make $n$ the last bad level | not formalized | | | No theorem in Lean states $D_P(101)<13.99378<D_P(100)<13.99381$ or its consequence $N_P(D_P(100))\ge102$. These come from the exact signs of a program at the levels 100 and 101, and `small_levels` ends at $n=40$ for $P_n$. No claim in `target.md` and no step of the proof uses them. Step 4 in Lean, like the written one, does not assume that $D_f(n)$ increases with $n$. |

## The finite check and the example

`proof.md` does not prove the last paragraph of `target.md`. In Lean it is `small_levels` (module `SmallLevels`). For $P_n$ with $3\le n\le40$ and for $R_n$, $S_n$ with $3\le n\le20$, the kernel computes the coefficients of $f_n$ in the monic basis, up to a common positive factor, in dimension 4 and in one rational dimension $b$ just above the critical one. In dimension 4 the lowest allowed coefficient is positive, in $b$ it is negative, and in $b$ the other allowed coefficients are positive. By descent they are then positive in all dimensions between 4 and $b$. So `crossing` gives the critical dimension, and by (1.1) the lowest coefficient is positive in every dimension between 3 and the critical one (`small_level_of_check`, module `SmallRoutine`). The value $D_P(3)=10$ is `critical_dimension_three` (module `LevelThree`), from $P_3=(9x^2-1)/4$.

## Facts about the definitions

The generating function of the Gegenbauer polynomials is `gegenbauer_generating_function` (module `GeneratingFunction`), for $\lambda>0$, $-1\le x\le1$ and $-1<z<1$. Existence and uniqueness of the expansion for $\lambda>0$ are `gegenbauer_expansion` (module `Expansion`). The degrees and parities of $P_n$, $R_n$, $S_n$ and the exactness of the two quotients, for $n\ge1$, are `residue_polynomials`, and `lowest_allowed_index` says that `lowestIndex` is the lowest allowed index for $n\ge1$ (both in module `Residues`).
