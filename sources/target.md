# The lowest spin fails first: exact asymptotics of the critical dimensions of superstring and heterotic Cartan-scalar residues

## Abstract

For elastic scalar scattering, unitarity requires nonnegative Gegenbauer coefficients of the residue at each physical massive pole. All massive poles are physical for the massless external states considered here. Each level-n residue is a polynomial in the cosine of the scattering angle. The harmonics are on the sphere of directions in D−1 spatial dimensions. Arkani-Hamed, Eberhardt, Huang and Mizera expected finitely many failures for the superstring. We prove that at large n the lowest spin always fails first, at D = 2 log n + 2 + 2γ + o(1), and at 4 log n + 2 + 4γ + o(1) for heterotic Cartan scalars; γ is Euler's constant.

## Definitions

* For an integer n >= 1 and real x put t = n(x-1)/2 and u = -n(x+1)/2, so t + u = -n.
* P_n(x) = prod_{j=1}^{n-1} (t+j), with P_1 = 1. It has degree n-1 and parity (-1)^(n-1).
* R_n(x) = -( t u/(n+1) + n u/(t+1) + n t/(u+1) ) P_n(x)^2. After the apparent poles cancel this is an even polynomial
  of degree 2n (R_1 = (x^2+15)/8, R_2 = (x^4+11x^2)/3).
* S_n(x) = (x^2+3) R_n(x), an even polynomial of degree 2n+2.
* For real D > 3 put lambda = (D-3)/2 > 0. The Gegenbauer polynomials C_J^(lambda) are defined by
  (1-2xz+z^2)^(-lambda) = sum_{J>=0} C_J^(lambda)(x) z^J. Every polynomial f has a unique expansion
  f = sum_J b_J(f;D) C_J^(lambda).
* Allowed indices: for P_n, the J with 0 <= J <= n-1 and J = n-1 (mod 2); for R_n, the even J with 0 <= J <= 2n;
  for S_n, the even J with 0 <= J <= 2n+2.
* A member f_n of one of the three families is *positive in D* if b_J(f_n;D) > 0 for every allowed J.
* e(f_n) is the lowest allowed index: e(P_n) = 0 for n odd, e(P_n) = 1 for n even, and e(R_n) = e(S_n) = 0.
* k(P) = 1 and k(R) = k(S) = 2.
* D_f(n) = sup( {3} ∪ {D > 3 : f_n is positive in D} ) in [3, infinity] is the *critical dimension* at level n.
* N_f(D) is the least integer N >= 1 such that f_n is positive in D for every n >= N (infinity if there is none).
  Thus N_f(D) - 1 is the last level with a non-positive allowed coefficient, when there is one.
* log is the natural logarithm, gamma = 0.5772... is Euler's constant, zeta is the Riemann zeta function.

## Theorem

There is an integer n_0 such that the following holds for each family f in {P, R, S}, with k = k(f).

**(a) The lowest spin decides.** Let n >= n_0. Then 3 < D_f(n) < infinity, and the set of D > 3 in which f_n is positive is
exactly the open interval (3, D_f(n)). At D = D_f(n) the lowest allowed coefficient b_{e(f_n)} is zero and every other allowed
coefficient is strictly positive. Moreover D_f(n) is the only zero of D -> b_{e(f_n)}(f_n;D) in the interval
3 < D <= 2k log n + 6, and this coefficient is negative for D_f(n) < D <= 2k log n + 6.

**(b) Critical dimension.** As n -> infinity,

    D_f(n) = 2k (log n + gamma) + 2 + 2(zeta(2)+zeta(3))/log n + O(1/(log n)^2).

So D_P(n) = 2 log n + 2 + 2 gamma + o(1), while D_R(n) and D_S(n) are both 4 log n + 2 + 4 gamma + o(1).

**(c) First level of the positive tail.** N_f(D) is finite for every real D > 3, and as D -> infinity

    log N_f(D) = (D-2)/(2k) - gamma - 2(zeta(2)+zeta(3))/D + O(1/D^2).

In particular N_P(D) ~ e^{-1-gamma} e^{D/2}, and N_R(D) ~ N_S(D) ~ e^{-1/2-gamma} e^{D/4}, where ~ means that the ratio tends to 1.

**(d) Finiteness.** For every real D > 3 only finitely many pairs (n,J), J allowed, satisfy b_J(P_n;D) <= 0, or b_J(R_n;D) <= 0, or
b_J(S_n;D) <= 0. For each family all such pairs have n < N_f(D), and by (c) the bound N_f(D) is optimal.

## Relation to a published expectation

For the superstring residue, N. Arkani-Hamed, L. Eberhardt, Y.-t. Huang and S. Mizera (arXiv:2201.11575, Section 4.3.1) compare the first two
terms of a fixed-spin expansion in 1/log n and write: "Hence we expect the couplings [...] to be positive for n >~ e^{gamma(D-2)/2} for
all dimensions. [...] However, we were unable to turn this approximate inequality into a rigorous bound". (The displayed symbols are transcribed
into plain text.) Part (c) confirms the finiteness and gives the true scale: the last level at which P_n has a non-positive allowed coefficient is
(1+o(1)) e^{(D-2)/2 - gamma}. This is exponentially larger in D than e^{gamma(D-2)/2}.

## Scope

The integer n_0 and the constants in the O-terms exist but are not computed. Statement (a) is not claimed for small n. (An exact
computation finds, for P_n with 3 <= n <= 40 and for R_n and S_n with 3 <= n <= 20, that at the first zero of the lowest allowed
coefficient all other allowed coefficients are positive; for example D_P(3) = 10. This is a finite check, separate from the theorem.)
