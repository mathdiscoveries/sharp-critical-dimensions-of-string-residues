# Proof

> This package omits the external script described here. It includes `compute.py`.

Notation is that of `target.md`. Throughout lambda = (D-3)/2 > 0, L = log n, and k = 1 for P_n, k = 2 for R_n and S_n.
Constants c, C > 0 are absolute and may change from line to line. "n large" means n >= some absolute constant.
The only exception is made inside the arguments by sequences in Sections 4 and 5. There constants, O- and o-terms and the meaning of "n large" may depend on
the sequence that is being treated. This is said again at those places, together with the reason why the thresholds in Propositions B1 and B2 are still absolute.
A_n(x) = prod_{j=2}^{n-2} (t+j) for n >= 3 (empty product 1 for n = 3); it has degree n-3.

**Plan.** Dimensions D near 2k log n correspond to lambda near kL. Section 1 collects tools. Section 2 treats allowed low spins J <= sqrt(n) L/20
by comparing the integrands across the sign change at s = 1 on [0,2], where x = 1-2s/n, and bounding the remaining tail. (For large n the residue changes sign more than once on the full interval [-1,1] in x.)
In the window 2kL <= D <= 2kL+6 a nonnegative lowest coefficient then forces the other allowed low spins to be positive. Section 3 computes the lowest coefficient.
Sections 4 and 5 prove, for large n, positivity for the allowed middle and high spins of P_n, P_n^2 and P_n A_n at the single value lambda = m = ceil(kL + 3/2).
Section 6 combines these: it transfers positivity to P_n, R_n and S_n for all allowed J > sqrt(n) L/20 throughout 3 < D <= 2kL+6, and then proves the Theorem.

## 1. Tools

### 1.1 Classical facts (lambda > 0)

* (F1) x C_0 = C_1/(2 lambda), and x C_J = [(J+1) C_{J+1} + (J+2 lambda-1) C_{J-1}] / (2(J+lambda)) for J >= 1. All coefficients are > 0.
* (F2) For Lambda > lambda > 0,
  C_J^(Lambda) = sum_{0<=i<=J/2} [ (Lambda-lambda)_i (Lambda)_{J-i} (J-2i+lambda) / (i! (lambda)_{J-i+1}) ] C_{J-2i}^(lambda), with all coefficients > 0.
* (F3) b_J(f) is a positive multiple of int_{-1}^1 f C_J (1-x^2)^{lambda-1/2} dx, and (Rodrigues, integration by parts) a positive multiple of
  int_{-1}^1 f^{(J)}(s) (1-s^2)^{J+lambda-1/2} ds.
* (F4) (C_J^(lambda))' = 2 lambda C_{J-1}^(lambda+1) for J >= 1, while C_0^(lambda) = 1 has derivative 0. For every J >= 0, C_J^(lambda) has J simple zeros in (-1,1), attains its maximum modulus on [-1,1] at x = 1, and
  y = C_J^(lambda) solves (1-x^2) y'' - (2 lambda+1) x y' + J(J+2 lambda) y = 0.
* (F5) e^{xY} = Gamma(lambda) (Y/2)^{-lambda} sum_J (J+lambda) I_{J+lambda}(Y) C_J^(lambda)(x).
* (F6) int_0^pi sin^{2a}(phi) (1-2z cos(phi)+z^2)^{-M} dphi = B(a+1/2,1/2) 2F1(M, M-a; a+1; z^2) for |z| < 1, a > -1/2 (Gradshteyn-Ryzhik 3.665.2).
* (F7) (DLMF 10.41.3 and 10.41(iii)) As nu -> infinity, uniformly for |arg z| <= pi/2 - eps,
  I_nu(nu z) = e^{nu eta} (2 pi nu)^{-1/2} (1+z^2)^{-1/4} (1+O(1/nu)), eta = sqrt(1+z^2) + log( z/(1+sqrt(1+z^2)) ).

**Monotonicity.** Let f have the parity of its allowed indices and let 0 < lambda < Lambda. By (F2), for each allowed J,

    b_J(f;lambda) = sum_{J' >= J, J' = J (2)} (positive number) * b_{J'}(f;Lambda).                             (1.1)

(I write b_J(f;lambda) for the coefficient at D = 2 lambda+3.) Consequently:

* (M1) if f is positive at Lambda, it is positive at every lambda in (0,Lambda);
* (M2) if b_{J'}(f;Lambda) > 0 for every allowed J' >= J_*, then b_J(f;lambda) > 0 for every allowed J >= J_* and every lambda in (0,Lambda].

### 1.2 Algebra of R_n

Let n >= 3. From u+1 = -(t+n-1) we get P_n = -(t+1)(u+1) A_n = (t+1)(t+n-1) A_n. Also t+u = -n gives u(u+1)+t(t+1) = t^2+u^2-n. So

    R_n = P_n A_n [ (tu/(n+1)) (t+1)(u+1) + n (t^2+u^2-n) ].

With tu = -n^2(x^2-1)/4, (t+1)(u+1) = tu-n+1 and t^2+u^2 = n^2(x^2+1)/2, the bracket is q_n(x) = a x^4 + b x^2 + c_0 with
a = n^4/(16(n+1)), b = n^3/2 - n^4/(8(n+1)) + n^2(n-1)/(4(n+1)), c_0 = n^4/(16(n+1)) - n^2(n-1)/(4(n+1)) + n^3/2 - n^2.
All three are positive for n >= 3: n^4/(8(n+1)) < n^3/8, and n^3/2-n^2 >= n^2/2 > n^2(n-1)/(4(n+1)). Thus

    R_n = P_n A_n q_n,   q_n > 0 on the real line.                                                       (1.2)

Alternatively, -nu/(t+1) = n + n(n-1)/(t+1), -nt/(u+1) = n + n(n-1)/(u+1), and 1/(t+1) + 1/(u+1) = (n-2)/((t+1)(t+n-1)). Hence

    R_n = [ n^2 x^2/(4(n+1)) + n(7n+8)/(4(n+1)) ] P_n^2 + n(n-1)(n-2) P_n A_n.                              (1.3)

Finally t+j = nx/2 + (j-n/2) gives A_n(x) = P_{n-2}(nx/(n-2)).

## 2. Low spins: the lowest coefficient controls the others

In this section and the next, lambda lies in the **window**

    lambda = kL + sigma - 1/2,   -1 <= sigma <= 2.                                                      (2.1)

This is 2kL <= D <= 2kL+6. Here sigma is the coordinate in the window; it may be negative and is not one of the constants c. Put a_* = lambda + 1/2 = kL + sigma, J_1 = sqrt(n) L/20 and e = e(f_n).

**Substitution.** Put x = 1-2s/n. Then t = -s, 1-x^2 = (4s/n)(1-s/n), and

    P_n = (n-1)! p(s),  p(s) = Gamma(n-s)/(Gamma(n) Gamma(1-s));    A_n = Gamma(n-1-s)/Gamma(2-s).

Define F = p for P_n, F = R_n/(n (n-1)!)^2 for R_n, F = S_n/(4 (n(n-1)!)^2) for S_n. With c_J(x) = C_J^(lambda)(x)/C_J^(lambda)(1),
parity and (F3) show that for every allowed J the coefficient b_J(f_n) is a positive multiple of

    I_J = int_0^{n/2} F(s) c_J(1-2s/n) w(s) ds,   w(s) = s^{lambda-1/2} (1-s/n)^{lambda-1/2}.                 (2.2)

Indeed, for allowed J the product f_n C_J is even, so its integral over [-1,1] against (1-x^2)^{lambda-1/2} is twice the integral over [0,1], which is 0 <= s <= n/2.
For J of the other parity f_n C_J is odd and b_J(f_n) = 0, but the half-range integral I_J need not vanish: for P_6 at D = 6 one has b_0 = 0 and I_0 = 9/128.
Below, (2.2) is used only for allowed J, namely for J = e and for the allowed J with e < J <= J_1.

**Shape of F.** In terms of s,

    R_n = ((n-1)!)^2 p^2 [ n(n-s)/(1-s) - s(n-s)/(n+1) - ns/(n-1-s) ].                                     (2.3)

Uniformly on [0,2], Gamma(n-s)/Gamma(n) = n^{-s}(1+O(1/n)). Since 1/Gamma(1-s)^2 is divisible by (1-s) in the entire functions, (2.3) gives

    F(s) = n^{-ks} ( h(s) + O(1/n) ) on [0,2],  h(s) = 1/Gamma(1-s) if k = 1,  h(s) = 1/(Gamma(1-s) Gamma(2-s)) if k = 2.     (2.4)

(For S_n note (x^2+3)/4 = 1+O(1/n) on this range.) **Exact signs:** for n > 4,

    F > 0 on (0,1),   F(1) = 0,   F < 0 on (1,2).                                                       (2.5)

For P_n this is the sign of 1/Gamma(1-s). For R_n, S_n use (1.2): the sign is that of P_n A_n, i.e. of 1/(Gamma(1-s) Gamma(2-s)).

**Size.** Put Z = n^{-k} L^{-1/2}. For s in [1-L^{-1/2}, 1], log s - s >= -1-(1-s)^2 (n large), so s^{a_*-1} n^{-ks} >= c n^{-k}. Also h(s) >= c(1-s) on [0,1]. With (2.4),

    int_0^1 (1-s) F(s) w(s) ds >= c n^{-k} int_{1-L^{-1/2}}^1 (1-s)^2 ds - C n^{-k-1} >= c Z/L.                (2.6)

**Lemma 2.1 (tail).** T := int_2^{n/2} s |F(s)| w(s) ds <= Z n^{-1/5} for n large, uniformly in the window.

*Proof.* For 2 <= s <= n/2, |1/Gamma(1-s)| = Gamma(s)|sin(pi s)|/pi <= Gamma(s), so |p(s)| <= beta(s) := Gamma(s) Gamma(n-s)/Gamma(n). The bracket in (2.3) is
at most n^2 + n + 2n <= 3n^2 in modulus (note ns/(n-1-s) <= 2n for large n). So |F| <= 3 beta(s)^k. Also w(s) <= s^{lambda-1/2} = s^{a_*-1}.

* On [2,30]: beta(s) <= C n^{-s}, so the integrand is at most C exp( kL(log s - s) ). Since log s - s decreases for s > 1, this is at most C n^{-k(2-log 2)} <= C n^{-1.306k}.
* On [30, sqrt n]: digamma(v) >= log(v-1) gives Gamma(n)/Gamma(n-s) >= (n/2-1)^s, and Gamma(s) <= s^s, so beta(s) <= (3/sqrt n)^s <= n^{-s/3}. As log s <= s/6 for s >= 30,
  the integrand is at most C s^2 n^{-ks/6}, and the integral is at most C n^{-5k}.
* On [sqrt n, n/2]: beta is log-convex and symmetric about n/2, hence decreasing, so beta(s) <= n^{-sqrt(n)/3}. The integral is at most C n^{kL+5} n^{-k sqrt(n)/3}.

The sum is at most C n^{-1.306k} <= Z n^{-1/5} for n large. QED

**Lemma 2.2 (Gegenbauer polynomials near x = 1).** Let n be large, lambda in the window, 1 <= J <= J_1. Put N = J(J+2 lambda), K = 2N/(2 lambda+1) and
r_J = c_J'/c_J. On [1-4/n, 1] we have c_J > 0 and K/2 <= r_J <= K. Moreover c_J(1-2/n) >= n^{-1/50}, and |c_J'| <= K/2 on [-1,1].

*Proof.* By (F4), c_J' is a positive multiple of C_{J-1}^(lambda+1), so |c_J'| <= c_J'(1) on [-1,1], and the differential equation at x = 1 gives c_J'(1) = N/(2 lambda+1) = K/2.
For n large, L <= 2 lambda+1 and lambda <= 3L, hence N <= nL^2/400 + 6 sqrt(n) L^2/20 <= nL^2/200 <= n(2 lambda+1)^2/200.
Where c_J > 0, r = r_J satisfies the Riccati equation (1-x^2) r' = (2 lambda+1) x r - N - (1-x^2) r^2.
Go down from x = 1, where r = K/2. If r reached the value K in [1-4/n,1], let x_0 be the largest such point; then r'(x_0) <= 0. But 1-x_0^2 <= 8/n, so

    (1-x_0^2) r'(x_0) >= N(2x_0-1) - (8/n) 4N^2/(2 lambda+1)^2 >= N( 0.8 - 32/200 ) > 0   (x_0 >= 0.9),

a contradiction. So r < K as long as c_J > 0. Since r would tend to +infinity at the largest zero of c_J, c_J has no zero in [1-4/n,1]. This gives the upper bound for r and
c_J(1-2/n) >= exp(-2K/n) = exp(-4N/(n(2 lambda+1))) >= exp(-L/50). On the right of the largest zero, r = sum_i 1/(x-zeta_i) is decreasing, so r >= r(1) = K/2. QED

**Proposition A.** For n large, every f in {P,R,S}, every lambda in the window and every allowed J with e < J <= J_1:

    b_e(f_n;lambda) >= 0   implies   b_J(f_n;lambda) > 0.

*Proof.* On [0,2] put rho(s) = c_J/c_e at x = 1-2s/n (here c_0 = 1, c_1 = x). Its derivative is rho' = -(2/n)(r_J - r_e) rho. Now J >= e+2 and K/2 = J(J+2 lambda)/(2 lambda+1) >= J. If e = 0 then r_e = 0;
if e = 1 then J >= 3 and r_e = 1/x <= 3/2 <= K/4. So r_J - r_e >= K/4 > 0 and rho is decreasing with rho(0) = 1. In particular n^{-1/50} <= rho(1) <= 1, and for 0 <= s <= 1

    rho(s) - rho(1) >= (K/(2n)) (1-s) rho(1).

Consider I_J - rho(1) I_e = int_0^{n/2} F w ( c_J - rho(1) c_e ) ds, the functions c being taken at 1-2s/n.

* On [0,2] the integrand is F w c_e (rho(s)-rho(1)) >= 0, by (2.5) and because rho is decreasing. By (2.6) and c_e >= 1/2, the part [0,1] contributes at least (K/(4n)) rho(1) c Z/L.
* On [1,n/2] the s-derivative of c_J - rho(1) c_e is at most (2/n)(K/2+1) <= 2K/n in modulus, and the function vanishes at s = 1. So on [2,n/2] it is at most (2K/n)(s-1) <= (2K/n) s in modulus, and the part [2,n/2] of the integral is at most (2K/n) T <= (2K/n) Z n^{-1/5} in modulus.

Therefore I_J - rho(1) I_e >= (K Z/n) ( c n^{-1/50}/L - 2 n^{-1/5} ) > 0 for n large. As I_e >= 0 and rho(1) > 0, I_J > 0. QED

## 3. The lowest coefficient

**Proposition C.** Put M = k(L+gamma) and a_* = M + c', so c' = sigma - k gamma is bounded. Uniformly in the window, b_e(f_n;lambda) is a positive multiple of

    -c' + ( k zeta(2)(1 + 3c'/2) + k zeta(3) )/M + O(1/M^2).                                            (3.1)

*Proof.* On [0,2], c_e(1-2s/n) = 1+O(1/n) and (1-s/n)^{lambda-1/2} = 1+O(L/n). By (2.4) and Lemma 2.1,

    I_e = int_0^2 s^{a_*-1} e^{-kLs} ( h(s) + O(L/n) ) ds + O(Z n^{-1/5}).

From log Gamma(1+z) = -gamma z + zeta(2) z^2/2 - zeta(3) z^3/3 + ... and 1/Gamma(z) = z/Gamma(1+z), with z = 1-s,

    h(s) = z Gamma(1+z)^{-k} = e^{k gamma z} g(z),   g(z) = z - (k zeta(2)/2) z^3 + (k zeta(3)/3) z^4 + g_5 z^5 + O(z^6) for |z| <= 1.

(g is entire.) Since e^{-kLs} e^{k gamma(1-s)} = e^{k gamma} e^{-Ms}, the main integral is e^{k gamma} int_0^2 s^{a_*-1} e^{-Ms} g(1-s) ds.
Let X have the Gamma distribution with density s^{a_*-1} e^{-Ms} M^{a_*}/Gamma(a_*), and Z' = Gamma(a_*) M^{-a_*}; by Stirling Z' is comparable to Z. Its cumulants are a_*/M, a_*/M^2, 2a_*/M^3, 6a_*/M^4, .... So with z = 1-X

    E z = -c'/M,   E z^3 = -(2+3c')/M^2 + O(M^{-3}),   E z^4 = 3/M^2 + O(M^{-3}),   E z^5 = O(M^{-3}),   E z^6 = O(M^{-3}).

Replacing int_0^2 by int_0^infinity for the Taylor polynomial costs O(Z' n^{-1/5}), because s^{a_*-1} e^{-Ms} s^6 is integrated over s >= 2, where M(log s - s) <= -1.3 M and it decays exponentially. Hence

    I_e = e^{k gamma} Z' [ -c'/M + k zeta(2)(2+3c')/(2M^2) + k zeta(3)/M^2 + O(M^{-3}) ].

Multiply by M. QED

**Consequences.** Since 0 < k gamma < 1.2, for n large b_e > 0 at sigma = -1 and b_e < 0 at sigma = 2. Any zero of b_e in the window has c' = O(1/M), and then (3.1) gives

    c' = k(zeta(2)+zeta(3))/M + O(M^{-2}) = (zeta(2)+zeta(3))/log n + O(1/(log n)^2).                      (3.2)

As D = 2 lambda+3 = 2a_*+2 = 2M+2+2c', such a zero lies at

    D = 2k(log n+gamma) + 2 + 2(zeta(2)+zeta(3))/log n + O(1/(log n)^2).                                 (3.3)

## 4. Middle spins

From here on lambda = m := ceil(kL + 3/2), an integer; m = kL+O(1). Put nu = J+m.
Let g be P_n (k = 1), or one of P_n^2, P_n A_n (k = 2); "J allowed for g" means J <= deg g and J = deg g (mod 2).

**Proposition B1.** For n large, b_J(g;m) > 0 for every allowed J with sqrt(n) L/40 <= J <= sqrt(n) L^2.

### 4.1 Contour representation

P_n = (n-1)! [z^{n-1}] (1-z)^{-t-1}. In Cauchy's integral put z = 1-e^{-2y}; then dz = 2e^{-2y} dy, z^{-n} = e^{ny}(2 sinh y)^{-n}, (1-z)^{-t-1} = e^{2y(t+1)} and 2t = nx-n, so

    P_n(x) = 2(n-1)! (1/2 pi i) \oint (2 sinh y)^{-n} e^{nxy} dy    (small circle around 0).

Since A_n(x) = P_{n-2}(nx/(n-2)), also A_n(x) = 2(n-3)! (1/2 pi i) \oint (2 sinh y)^{-(n-2)} e^{nxy} dy. Multiplying and using (F5), b_J(g;m) is a positive multiple of

    B = (1/2 pi i)^k \oint...\oint prod_{i=1}^k (2 sinh y_i)^{-n_i} G(Y) dy_1..dy_k,   Y = y_1+..+y_k,   G(Y) = Y^{-m} I_nu(nY),     (4.1)

with n_1 = n and, for k = 2, n_2 = n (for P_n^2) or n_2 = n-2 (for P_n A_n). G is Y^J times an even entire function. So the only singularities in each y_i are in i pi Z, and each contour may be
the boundary of the rectangle |Re y| <= xi, |Im y| <= pi/2, where

    xi = (1/2) log(n/r),   1 <= r <= L^3 to be chosen.

**Bessel function and local variables.** Put kappa = nu^2/(2n); in our range c L^2 <= kappa <= C L^4. Let

    Phi(Y) = -kappa/Y - (m+1/2) log Y,   Y_r = k xi = k(L - log r)/2,   b(r) = (1/2) Phi'(Y_r) = kappa/(2Y_r^2) - (m+1/2)/(2Y_r).

**Choice of r.** Let b_0 = b(1) = 2 kappa/(k^2L^2) - (m+1/2)/(kL). Since kappa >= cL^2 and (m+1/2)/(kL) -> 1, b_0 >= -1+c for n large. It is enough to treat sequences n -> infinity (with J = J(n)) of the following two types, because a sequence of counterexamples would have a subsequence of one type.
In detail: if Proposition B1 were false, there would be counterexamples (g,n,J) with n arbitrarily large, hence a sequence of them with n -> infinity, one fixed g and one fixed type. For every sequence of this kind we show that B > 0 for all but finitely many of its members.
This is a contradiction, so the threshold for n in Proposition B1 is absolute. Within the treatment of one sequence, from here to the end of Section 4, the constants c, C, the O- and o-terms and the meaning of "n large" may therefore depend on the sequence, in Type I in particular on b_*.
They never depend on the points y_i or q_i of the contours.

* Type I: b_0 -> b_* in [-1+c, infinity). Take r = 1. Then kappa = O(L^2), with a constant that depends on b_*: for n large b_0 <= b_*+1 and (m+1/2)/(kL) <= 2, so kappa = (k^2L^2/2)( b_0 + (m+1/2)/(kL) ) <= 2(b_*+3)L^2.
  (No absolute constant serves for all sequences, since kappa/L^2 -> (k^2/2)(b_*+1) and b_* can be any large number.) Put b = b_0.
* Type II: b_0 -> infinity. The continuous function b(r)-r is positive at r = 1 and negative at r = L^3, because b(r) <= kappa/(2Y_r^2) <= C L^2 for 1 <= r <= L^3. Let r be a zero of it. Put b = b(r) = r.
  As b(r) >= c kappa/L^2 - C, and kappa/L^2 -> infinity, r -> infinity. Also kappa = 2rY_r^2 + (m+1/2)Y_r <= C r L^2, here with an absolute C, because Y_r <= kL/2.

In both types kappa <= C r L^2, where C depends on b_* in Type I.

### 4.2 Reduction to the right half

Call (y_i) *core* if Re y_i >= 1 for all i or Re y_i <= -1 for all i. For y on the contour let eta = |Re y|. On horizontal sides e^{n eta}|2 sinh y|^{-n} = (1+e^{-2 eta})^{-n} <= 1. On the right vertical side Re y = xi put q = n e^{-2y}.
Then |q| = r and 2 sinh y = e^y(1-q/n), so e^{n xi}|2 sinh y|^{-n} = |1-q/n|^{-n} <= (1-r/n)^{-n} <= 2e^r for n large. On the left vertical side Re y = -xi put q = n e^{2y} instead. Then again |q| = r, and 2 sinh y = -e^{-y}(1-q/n) with |e^{-y}| = e^{xi}, so the same identity and the same bound hold there.
For the exponent n-2 instead of n there is an extra factor |2 sinh y|^2 <= 4n.
From |I_nu(z)| <= (|z|/2)^nu e^{|Re z|}/Gamma(nu+1) we get |G(Y)| <= |Y|^J (n/2)^nu e^{n|Re Y|} <= e^{C sqrt(n) L^3} e^{n|Re Y|}.

If (y_i) is not core, then either some |Re y_i| < 1, which gives a factor (1+e^{-2})^{-n}; or k = 2, |Re y_i| >= 1 and the signs differ, so |Re Y| <= |Re y_1|+|Re y_2|-2, which gives a factor e^{-2n}.
So the integrand at non-core points is at most exp(-cn + C sqrt(n) L^3 + C r) <= e^{-cn/2}, and

    non-core part of B = O(e^{-cn/2}).                                                                  (4.2)

The map (y_i) -> (-y_i) preserves the contours and their orientation and exchanges the two halves of the core. It preserves the integrand times dy_1..dy_k: for k = 2 the product of the two sinh-factors is even, because the sum n_1+n_2 of their exponents is even (for odd n each factor alone is odd), G is even because J is even, and dy_1dy_2 does not change;
for k = 1 the signs (-1)^n, (-1)^J = (-1)^{n-1} and -1 (from dy) multiply to 1. So B = 2B_+ + O(e^{-cn/2}), with B_+ the integral over Re y_i >= 1.

### 4.3 The integrand on the right half

There Re Y >= k and |Im Y| <= k pi/2, so |arg Y| <= arctan(pi/2) < pi/2. In (F7) take z = nY/nu; |z| >= c sqrt(n)/L^2 -> infinity. Then nu eta = nY - nu^2/(2nY) + O(nu^4/n^3), (1+z^2)^{-1/4} = z^{-1/2}(1+o(1)), and nu -> infinity. So uniformly

    G(Y) = (2 pi n)^{-1/2} e^{nY} H(Y) (1+o(1)),   H(Y) = e^{Phi(Y)} = exp(-kappa/Y) Y^{-m-1/2}.             (4.3)

Use q_i = n e^{-2y_i}, dy_i = -dq_i/(2q_i), Y = (kL - sum_i log q_i)/2. Then e^{ny}(2 sinh y)^{-n} = (1-q/n)^{-n} and e^{ny}(2 sinh y)^{-(n-2)} = (n/q)(1-q/n)^{-(n-2)}.
The right half of the contour, traversed counterclockwise, runs in the variable q from the negative axis (arg q = pi) at |q| = e^{-2}n in to |q| = r, around the circle |q| = r to arg q = -pi, and back out. Reversing it (absorbing the sign of dy = -dq/(2q))
gives a Hankel contour H_r traversed in the standard direction: in along arg q = -pi, counterclockwise around |q| = r, out along arg q = pi. So

    B_+ = (2 pi n)^{-1/2} 2^{-k} (1/2 pi i)^k int_{H_r^k} prod_i (1-q_i/n)^{-n_i} (n/q_2)^{delta} H(Y) (1+o(1)) prod_i dq_i/q_i,         (4.4)

with delta = 1 for P_n A_n and delta = 0 otherwise.

**Truncation.** The value of H at q_i = r is H(Y_r) >= exp(-C r L - C L log L), since kappa/Y_r <= C r L. If |q_i| >= rL^2 for some i, then q_i is on a ray, and
(1+|q_i|/n)^{-n} <= e^{-|q_i|/2} <= e^{-rL^2/2} (log(1+x) >= x/2 on [0,1]). The other sinh-factor is at most 2e^r, |H(Y)| <= 1 (as Re(1/Y) > 0 and |Y| >= 1), and the remaining factors are at most Cn. So the part of (4.4) with some |q_i| >= rL^2 is at most
C n L^2 e^{r - rL^2/2}, which is o( r^{-2k} e^{kr} H(Y_r) n^{delta} ). It is therefore negligible against the main term found below, and so is e^{-cn/2}, because e^{kr}H(Y_r) >= exp(-CL^4).

**Main part.** Let |q_i| <= rL^2 <= L^5 for all i. Then (1-q_i/n)^{-n_i} = e^{q_i}(1+o(1)) uniformly. Write log q_i = log r + omega_i, with omega_i = i phi_i (|phi_i| <= pi) on the circle, omega_i = l_i ± i pi (0 <= l_i <= 2 log L) on the rays, and W = sum omega_i.
Then Y = Y_r - W/2 and |W| = O(log L), so |Phi''| <= C(kappa/L^3 + 1/L) <= C r/L on the segment from Y_r to Y, and

    H(Y) = H(Y_r) exp( -bW + E_1 ),   |E_1| <= C r |W|^2/L <= C (r/L) sum_i |omega_i|^2.                   (4.5)

So the integrand of (4.4), with prod dq_i/q_i = prod d omega_i, equals e^{kr} H(Y_r) (n/r)^delta (1+o(1)) times

    prod_i exp( q_i - r - b omega_i ) * e^{-delta omega_2} * e^{E_1}.

*Majorant.* The bound for |E_1| in (4.5) is a sum over i, and its term C(r/L)|omega_i|^2 is assigned to the factor with index i. (For k = 2, |E_1| itself need not be bounded by one of these terms alone.)
On the circle, Re(q_i - r - b omega_i) = -r(1-cos phi_i) <= -2r phi_i^2/pi^2, and the i-th term is C(r/L) phi_i^2. On the rays, b >= -1 gives Re(q_i-r-b omega_i) <= -r e^{l_i} - r + l_i,
and the i-th term is C(r/L)(l_i^2+pi^2) <= r/2 for n large, because l_i <= 2 log L. As |e^{-delta omega_2}| <= 1, for n large the modulus is at most prod_i mu(omega_i), where

    mu = exp(-c r phi^2) on the circle,   mu = exp(-r e^l - r/2 + l) on the rays.                           (4.6)

The rays contribute int mu dl <= e^{-r/2}/r, the circle O(r^{-1/2}).

*Type I* (r = 1, b -> b_*). E_1 -> 0 pointwise, and mu is a fixed integrable function, so dominated convergence gives

    B_+ (2 pi n)^{1/2} / ( H(Y_1) n^delta ) -> 2^{-k} prod_i (1/2 pi i) int_{H_1} e^q q^{-1-b_*-delta_i} dq = 2^{-k} prod_i 1/Gamma(1+b_*+delta_i),

with delta_1 = 0, delta_2 = delta, by Hankel's formula. This is positive because b_* > -1.

*Type II* (b = r -> infinity). The rays are negligible against r^{-1/2}. On the circle put phi_i = psi_i/sqrt(r). Then q_i - r - b omega_i = r(e^{i phi_i}-1-i phi_i) -> -psi_i^2/2, E_1 -> 0 and e^{-delta omega_2} -> 1, with majorant e^{-c psi^2}. Hence

    B_+ (2 pi n)^{1/2} / ( e^{kr} H(Y_r) (n/r)^delta ) = 2^{-k} (2 pi r)^{-k/2} (1+o(1)) > 0.

In both types B > 0 for n large, contradicting a sequence of counterexamples. This proves Proposition B1. QED

## 5. High spins

**Proposition B2.** For n large, b_J(g;m) > 0 for every allowed J with sqrt(n) L^2 <= J <= deg g, where g is P_n, P_n^2 or P_n A_n.

### 5.1 Representation on a circle

Let x = (w+1/w)/2, |w| > 1, Zeta = w^{-2}, R = |Zeta|, delta = 1-R.

**(i) Kernel.** For every polynomial f,

    b_J(f;m) = kappa_J (1/2 pi i) \oint f(x(w)) w^{-J-1} (1-Zeta) F_J(Zeta) dw,   F_J(Zeta) = 2F1(1-m, J+1; J+m+1; Zeta),  kappa_J > 0.       (5.1)

*Proof.* Insert f^{(J)}(s) = (J!/2 pi i) \oint f(x)(x-s)^{-J-1} dx (over an ellipse |w| = const) in the second form of (F3). As x-s = (w/2)(1-2s/w+w^{-2}), (F6) with M = J+1, a = J+m, s = cos phi shows
int_{-1}^1 (1-s^2)^{J+m-1/2}(x-s)^{-J-1} ds = (positive constant) w^{-J-1} F_J(Zeta). Finally dx = (1/2)(1-Zeta) dw. QED

By Euler's integral F_J(Zeta) = E (1-beta Zeta)^{m-1}, beta ~ Beta(J+1,m). Expand 1-beta Zeta = (1-Zeta) + Zeta(1-beta) and use E(1-beta)^j = (m)_j/(J+m+1)_j <= (2m/J)^j for j < m, binom(m-1,j) <= m^j/j!. For |Zeta| < 1:

    | F_J(Zeta)/(1-Zeta)^{m-1} - 1 | <= exp( 2m^2/(J|1-Zeta|) ) - 1.                                        (5.2)

**(ii) P_n.** We have P_n(x) = (n/2)^{n-1} prod_{j=1}^{n-1}(x-x_j), x_j = 1-2j/n. For a = cos(alpha), x-a = (w/2)(1-e^{i alpha}/w)(1-e^{-i alpha}/w). Let l(a) = log(x-a), with principal logarithms of the last two factors and a fixed value of log(w/2). Then l(a) = log(w/2) - 2 sum_{j>=1} T_j(a) w^{-j}/j.
Since (1/2) int_{-1}^1 T_j = 1/(1-j^2) for even j and 0 for odd j,

    (1/2) int_{-1}^1 l(a) da = log(w/2) + psi(Zeta),   psi(Zeta) = sum_{j>=1} Zeta^j/(j(4j^2-1)).

The x_j are the interior nodes of the trapezoidal rule on [-1,1] with step 2/n; its error is at most (1/8)(2/n)^2 int|l''|, and exp((l(1)+l(-1))/2) = (w/2)(1-Zeta). Therefore

    P_n(x(w)) = (n/4)^{n-1} w^{n-1} (1-Zeta)^{-1} exp( n psi(Zeta) + E ),   |E| <= (1/(4n)) int_{-1}^1 |x-a|^{-2} da <= pi/(4nd),      (5.3)

where d = dist(x,[-1,1]). (If the nearest point of [-1,1] is interior then d = |Im x| and the integral is <= pi/d. If it is an endpoint, |x-a|^2 >= d^2+v^2 with v the distance from a to it, and the integral is <= pi/(2d).)
Let |w| = e^rho, x = cosh(rho) C' + i sinh(rho) S' with C'^2+S'^2 = 1. For |p| <= 1, |x-p|^2 = C'^2 - 2 cosh(rho) p C' + p^2 + sinh^2(rho). If |p| cosh(rho) <= 1 its minimum over C' is sinh^2(rho)(1-p^2) >= sinh^4(rho)/cosh^2(rho) >= (cosh(rho)-1)^2;
otherwise its minimum over |C'| <= 1 is (cosh(rho)-|p|)^2 >= (cosh(rho)-1)^2. So d >= cosh(rho)-1 >= rho^2/2 >= delta^2/8, as rho = (1/2)log(1/R) >= delta/2. Hence

    |E| <= 2 pi/(n delta^2).                                                                          (5.4)

**(iii) A_n.** P_n/A_n = (t+1)(t+n-1) = n^2(x^2-1)/4 + n-1 = (n^2w^2/16)(1-Zeta)^2 (1+eps_1), |eps_1| <= 16R/(n delta^2).

**(iv) Result.** Let e_g = 1, 2, 4 and deg g = n-1, 2n-2, 2n-4 for g = P_n, P_n^2, P_n A_n; so deg g = kn - e_g. If n delta^2 -> infinity and J delta/m^2 -> infinity, (5.1)-(5.4) give, uniformly on |Zeta| = R,

    b_J(g;m) = (positive) (1/2 pi) int_{-pi}^{pi} Zeta^{-K} e^{kn psi(Zeta)} (1-Zeta)^{m-e_g} (1+o(1)) dtheta,  Zeta = R e^{i theta},  K = (deg g - J)/2.     (5.5)

(The integrand of (5.1) is even in w apart from dw/w, so the integral over arg w equals the one over theta = arg Zeta.)

As in Section 4 it suffices to treat sequences with n -> infinity for which K is constant or K -> infinity.
As there, constants, O- and o-terms and "n large" may depend on the sequence being treated: on the value of K when K is constant, and on the number R_1 in case (i) of Section 5.3. The integral in (5.5) is shown to be positive for all but finitely many members of each such sequence, and this excludes counterexamples with n arbitrarily large. So the threshold in Proposition B2 is absolute.

### 5.2 K constant

Take R = 1/n. Then delta -> 1, J ~ kn, so (5.5) applies. With Zeta = zeta/n, |zeta| = 1: kn psi(Zeta) -> k zeta/3 and (1-Zeta)^{m-e_g} -> 1, since m = O(log n). So the integral is n^K ( (k/3)^K/K! + o(1) ) > 0.

### 5.3 K -> infinity

**Saddle.** Let G_1(R) = R psi'(R) = sum_j R^j/(4j^2-1) = (1/2)[ 1 - (1-R) artanh(sqrt R)/sqrt R ], increasing from 0 to 1/2 on (0,1). As 0 < K/(kn) < 1/2, there is a unique R with kn G_1(R) = K. Then

    J + e_g = kn - 2K = kn delta artanh(sqrt R)/sqrt R.                                                  (5.6)

Here artanh(sqrt R)/sqrt R <= C(1+log(1/delta)). The right side of (5.6) increases with delta; for delta = 1/n it is O(L) < J, so delta >= 1/n, and then J <= C n delta L. Thus

    delta >= cJ/(nL) >= cL/sqrt(n),   n delta^2 >= cL^2 -> infinity,   J delta/m^2 >= cJ^2/(nL^3) >= cL -> infinity,           (5.7)

and (5.5) applies.

**Variance.** Let tau^2 = kn sum_j jR^j/(4j^2-1) >= knR/3. As K <= knR/(3 delta), passing to a subsequence we have one of:

* (i) R <= R_1 < 1. Then nR -> infinity and tau^2 is comparable to nR, with constants that depend on R_1: since j/(4j^2-1) <= 1/3, we have knR/3 <= tau^2 <= (kn/3) sum_j R^j <= knR/(3(1-R_1)).
  (The upper bound cannot have an absolute constant, because tau^2/(nR) -> infinity when R -> 1, as (ii) shows.)
* (ii) R -> 1. Then tau^2 = kn( (1/4) log(1/delta) + O(1) ).

On |Zeta| = R, Zeta^{-K} e^{kn psi(Zeta)} = R^{-K} e^{kn psi(R)} e^{Q(theta)}, with Q(0) = Q'(0) = 0, Q''(0) = -tau^2 and |Q'''| <= kn sum_j j^2R^j/(4j^2-1) <= knR/(3 delta).
Let V(theta) = ((1-Zeta)/(1-R))^{m-e_g}. Since |(1-Zeta)/(1-R) - 1| <= R|theta|/delta, |V| <= exp(mR|theta|/delta).

**Scaling theta = phi/tau.** First, mR/(delta tau) -> 0: in (i) it is at most C m (R/n)^{1/2}; in (ii) it is at most C L/( delta sqrt(n) log^{1/2}(1/delta) ) <= C/log^{1/2}(1/delta) by (5.7). Hence V -> 1 for fixed phi, and |V| <= e^{|phi|} for all theta, for n large.
Second, |Q+phi^2/2| <= |phi|^3 knR/(18 delta tau^3), which is O((nR)^{-1/2}) in (i) and O( 1/(delta sqrt(n) log^{3/2}(1/delta)) ) in (ii); both tend to 0.

**Majorant.** Re Q = -kn U, U = sum_j R^j(1-cos j theta)/(j(4j^2-1)) >= R(1-cos theta)/3 >= (2/(3 pi^2)) R theta^2.

* (i): Re Q <= -(2k/(3 pi^2)) nR theta^2 <= -c phi^2 for all |theta| <= pi, with c = 2(1-R_1)/pi^2 by the upper bound for tau^2 in (i). With |V| <= e^{|phi|} this is an integrable majorant.
* (ii), |theta| <= sqrt(delta), delta <= 1/4: for j <= 1/sqrt(delta) we have |j theta| <= 1, 1-cos(j theta) >= 0.45 j^2 theta^2 and R^j >= (1-delta)^{1/sqrt(delta)} >= 1-sqrt(delta) >= 1/2. So
  U >= (0.225/4) theta^2 sum_{j<=1/sqrt(delta)} 1/j >= theta^2 log(1/delta)/40, and Re Q <= -c phi^2. The majorant e^{|phi|-c phi^2} is integrable.
* (ii), sqrt(delta) <= |theta| <= pi: Re Q <= -cn delta and |V| <= (2/delta)^m <= e^{CL^2}, while n delta >= c sqrt(n) L. This part is at most e^{-c sqrt n}, negligible against 1/tau >= c/(nL)^{1/2}.

By dominated convergence the integral in (5.5) is R^{-K} e^{kn psi(R)} (1-R)^{m-e_g} (2 pi tau^2)^{-1/2} (1+o(1)) > 0. This proves Proposition B2. QED

## 6. Proof of the Theorem

**Step 1 (high spins of all three families).** Let n be large and m = ceil(kL+3/2). By B1 and B2, b_J(g;m) > 0 for g in {P_n} (k = 1), {P_n^2, P_n A_n} (k = 2) and all allowed J >= sqrt(n)L/40.
By (F1) the coefficient of C_J in x^2 g is a combination, with positive coefficients, of b_{J-2}(g), b_J(g), b_{J+2}(g) (those that exist). So by (1.3) b_J(R_n;m) > 0 for even J with sqrt(n)L/40+2 <= J <= 2n
(for J <= 2n-2 from the term with P_n^2, for J = 2n from x^2P_n^2), and since S_n = 3R_n+x^2R_n, b_J(S_n;m) > 0 for even J with sqrt(n)L/40+4 <= J <= 2n+2. In particular, for f in {P,R,S}, b_J(f_n;m) > 0 for all allowed J > J_1 = sqrt(n)L/20. By (M2)

    b_J(f_n;lambda) > 0   for all allowed J > J_1 and all 0 < lambda <= m.                                  (6.1)

The window (2.1) is contained in (0,m].

**Step 2 (part (a)).** By (6.1) and Proposition A, for lambda in the window: if b_e(f_n;lambda) >= 0, then b_J(f_n;lambda) > 0 for every allowed J > e.   (6.2)

By Section 3, b_e > 0 at the left end lambda_- = kL-3/2 of the window and b_e < 0 at the right end lambda_+ = kL+3/2. By (6.2) f_n is positive at lambda_-, so by (M1) on (0,lambda_-]. It is not positive at lambda_+.
The set of lambda at which f_n is positive is open (finitely many continuous coefficients) and, by (M1), closed downwards. So it is (0,lambda_*) with lambda_- < lambda_* < lambda_+.
At lambda_* continuity gives b_e >= 0, so (6.2) gives b_J > 0 for all allowed J > e; since f_n is not positive at lambda_*, b_e(f_n;lambda_*) = 0.
If b_e(f_n;lambda') >= 0 for some lambda' in (lambda_*, lambda_+], then by (6.2) all higher allowed coefficients are positive at lambda', and (1.1) with Lambda = lambda' gives b_e(f_n;lambda_*) > 0, a contradiction. So b_e < 0 on (lambda_*, lambda_+]; and b_e > 0 on (0,lambda_*).
With D_f(n) = 2 lambda_*+3 and 2 lambda_++3 = 2kL+6 this is (a).

**Step 3 (part (b)).** lambda_* is a zero of b_e in the window, so (3.3) is (b).

**Step 4 (part (c)).** By (b) D_f(n) -> infinity. For fixed D, all n >= n_0 with D_f(n) > D are positive in D by (a). So N_f(D) is finite.
Now let D -> infinity. There are levels n >= n_0 with D_f(n) <= D, and N_f(D)-1 is the largest of them, by (a). Put n_1 = N_f(D)-1. Then D_f(n_1) <= D < D_f(n_1+1), and log(n_1+1) - log n_1 = O(1/n_1), so (b) gives

    D = 2k(log N_f(D)+gamma) + 2 + 2(zeta(2)+zeta(3))/log N_f(D) + O(1/log^2 N_f(D)).

Hence log N_f(D) = D/(2k)+O(1), and substituting this in the third term, log N_f(D) = (D-2)/(2k) - gamma - (1/k)(zeta(2)+zeta(3))(2k/D) + O(1/D^2), which is (c). Exponentiating gives the two asymptotic equivalences.

**Step 5 (part (d)).** Each level has finitely many allowed J, and by definition no non-positive allowed coefficient occurs at a level n >= N_f(D). If N_f(D) > 1, one does occur at level N_f(D)-1. QED

## Remarks (not used in the proof)

* **Why the factor 2.** For D = 2k log n + O(1) the lowest coefficient samples the residue near x = 1-2s/n with s = (D-2)/(2k log n) approximately, so with s close to 1. There, by (2.4), P_n/(n-1)! is close to n^{-s}/Gamma(1-s), and R_n/(n(n-1)!)^2 is close to n^{-2s}/(Gamma(1-s)Gamma(2-s)). Both change sign first at s = 1,
  the zero x = 1-2/n nearest to forward scattering. Squaring the open-string factor doubles the decay rate, and so doubles the leading term 2 log n of the critical dimension. By (b) the ratio D_R(n)/D_P(n) tends to 2, and D_R(n) - 2 D_P(n) tends to -2.
* **Harmonic numbers.** Since log n + gamma = H_n + O(1/n), where H_n = 1+1/2+...+1/n, (b) reads D_f(n) = 2k H_n + 2 + 2(zeta(2)+zeta(3))/H_n + O(1/log^2 n).
* **Published expectation.** arXiv:2201.11575, Section 4.3.1, estimates from two terms of a fixed-spin expansion that positivity of the superstring coefficients should set in at n of order e^{gamma(D-2)/2}.
  That expansion has coefficients growing with D. When D and log n grow together the relevant quantity is 1/Gamma(1-s) at s = (D-2)/(2 log n), which stays positive until s = 1. This gives only the leading scale, log n close to (D-2)/2. The shift -gamma in the level e^{(D-2)/2 - gamma} of part (c) comes from the rate M = k(log n + gamma) in Section 3, here with k = 1, and from the inversion in Section 6.
* **Numbers.** The external script, which is not included here, brackets D_f(n) in exact rational arithmetic for small n, namely for P_n with 3 <= n <= 40 and n = 100 and for R_n and S_n with 3 <= n <= 20. These brackets come from the signs of all allowed coefficients at two rational dimensions and from (M1), (M2). The paper's own program, `compute.py`, also brackets these critical dimensions. As the paper describes it, its intervals for the consecutive small levels have width 2^{-14} in D, and at n = 100 it checks separate bounds for D_P(100).
  For larger n, up to 10^20, the external script finds in floating-point arithmetic a zero of the lowest coefficient close to the value (3.3), as a change of sign of the integral (2.2), and compares it with (3.3). It does not show that this zero is the first one, and it does not look at the other spins there. So these numbers illustrate (3.3); they are not computed values of D_f(n) or of N_f(D).
* **Constants, brackets and zeros in the program.** The external script compares the numerical constants used above: 2-log 2 > 1.306 and log 30 < 5 for Lemma 2.1, 32/200 < 0.8, as an inequality of rational numbers, for the sign of r'(x_0) in the proof of Lemma 2.2, and 2 gamma < 1.2 for the signs of b_e at sigma = -1 and sigma = 2 in Section 3.
  For P_n with 3 <= n <= 40 and for R_n and S_n with 3 <= n <= 20 it bisects in lambda and ends with rational numbers lo < hi, hi-lo = 2^{-17}, such that all allowed coefficients are positive at lambda = lo, while at lambda = hi the lowest one is <= 0 and all others are positive.
  Since D = 2 lambda+3, (M1) and continuity give 2 lo+3 < D_f(n) <= 2 hi+3. For these levels, the intervals from the external script have length 2^{-16} in D, while the wider intervals from `compute.py` mentioned above have length 2^{-14} in D. By (M2) only the lowest coefficient vanishes at D_f(n). For P_3 the right end is attained: hi = 7/2 and D_P(3) = 10.
  For P_29, P_40 and R_20 the program also finds a zero of the lowest coefficient from the integral (2.2) in floating-point arithmetic. It compares this zero, with a margin of 2*10^{-7} on each side, with both ends 2 lo+3 and 2 hi+3 of the exact interval, and the zero lies between them.
* **A zero at level n does not make n the last bad level.** D_f(n) need not increase with n. The exact signs computed by the external script give D_P(101) < 13.99378 < D_P(100) < 13.99381. By (M1) P_101 is not positive at D = D_P(100), so N_P(D_P(100)) >= 102.
  Step 4 makes no assumption of this kind: n_1 is defined there as the largest level n >= n_0 with D_f(n) <= D, and only D_f(n_1) <= D < D_f(n_1+1) is used. The program does not compute N_f(D). It illustrates the passage from (b) to (c) only as algebra, with a free variable in place of log N_f(D).
